import os


def maximal_sets(sets):
    ordered = sorted(set(sets), key=int.bit_count, reverse=True)
    kept = []
    for s in ordered:
        dominated = False
        for t in kept:
            if s & ~t == 0:
                dominated = True
                break
        if not dominated:
            kept.append(s)
    return kept


def components(mask, sets):
    left = mask
    result = []
    while left:
        seed = left & -left
        comp = seed
        while True:
            grown = comp
            for s in sets:
                if s & comp:
                    grown |= s
            grown &= mask
            if grown == comp:
                break
            comp = grown
        result.append(comp)
        left &= ~comp
    return result


def greedy_cover(mask, sets):
    rem = mask
    count = 0
    while rem:
        best = 0
        best_gain = 0
        for s in sets:
            gain = s & rem
            n = gain.bit_count()
            if n > best_gain:
                best_gain = n
                best = gain
        if not best:
            return 65
        rem &= ~best
        count += 1
    return count


def build_rarity_tables(mask, elem_sets):
    tables = []
    for shift in (0, 10, 20, 30):
        table = [0] * 1024
        for x in range(1, 1024):
            b = x & -x
            e = shift + b.bit_length() - 1
            if e < len(elem_sets) and mask >> e & 1:
                table[x] = table[x ^ b] + 1000 // elem_sets[e].bit_count()
            else:
                table[x] = table[x ^ b]
        tables.append(table)
    return tuple(tables)


def beam_cover(mask, sets, budget, rarity_tables, width=32):
    t0, t1, t2, t3 = rarity_tables
    states = {mask}
    for depth in range(1, budget + 1):
        nxt = set()
        for rem in states:
            for s in sets:
                reduced = rem & ~s
                if reduced != rem:
                    nxt.add(reduced)
        if 0 in nxt:
            return depth
        if depth == budget:
            break
        states = sorted(
            nxt,
            key=lambda r: (
                r.bit_count(),
                t0[r & 1023]
                + t1[(r >> 10) & 1023]
                + t2[(r >> 20) & 1023]
                + t3[(r >> 30) & 1023],
                r,
            ),
        )[:width]
    return None


def packing_cliques(mask, sets):
    vertices = []
    x = mask
    while x:
        b = x & -x
        vertices.append(b.bit_length() - 1)
        x -= b

    shared = [0] * mask.bit_length()
    for s in sets:
        x = s
        while x:
            b = x & -x
            shared[b.bit_length() - 1] |= s
            x -= b
    adj = [0] * mask.bit_length()
    for e in vertices:
        adj[e] = mask & ~shared[e] & ~(1 << e)

    best_size = 0

    def expand(cand, size):
        nonlocal best_size
        if size > best_size:
            best_size = size
        order = []
        colors = []
        left = cand
        color = 0
        while left:
            color += 1
            avail = left
            while avail:
                b = avail & -avail
                v = b.bit_length() - 1
                order.append(v)
                colors.append(color)
                left ^= b
                avail &= ~b
                avail &= ~adj[v]
        for i in range(len(order) - 1, -1, -1):
            if size + colors[i] <= best_size:
                return
            v = order[i]
            b = 1 << v
            expand(cand & adj[v], size + 1)
            cand &= ~b

    expand(mask, 0)
    return best_size


def root_simple_bound(mask, sets):
    sizes = [s.bit_count() for s in sets]
    if not sizes:
        return 99
    need = mask.bit_count()
    sizes = sorted(sizes, reverse=True)
    largest = sizes[0]
    lb = (need + largest - 1) // largest
    total = 0
    for i, z in enumerate(sizes, 1):
        total += z
        if total >= need:
            return max(lb, i)
    return 65


def solve_component(mask, sets):
    if not sets:
        return 65
    if sets[0] == mask:
        return 1

    ub = greedy_cover(mask, sets)
    root_lb = root_simple_bound(mask, sets)
    if root_lb >= ub:
        return ub

    m = len(sets)
    elem_sets = [0] * mask.bit_length()
    for i, s in enumerate(sets):
        bit = 1 << i
        x = s
        while x:
            b = x & -x
            elem_sets[b.bit_length() - 1] |= bit
            x -= b

    pack_max = packing_cliques(mask, sets)
    rarity_score = None
    active_score = None
    pivot_order = sorted(
        (e for e in range(len(elem_sets)) if mask >> e & 1),
        key=lambda e: (elem_sets[e].bit_count(), e),
    )
    pivot_rank = [len(pivot_order) + 1] * len(elem_sets)
    for rank, e in enumerate(pivot_order):
        pivot_rank[e] = rank
    pivot_tables = None
    dead = {}
    exact_failed = {}
    rarity_tables = None
    search_steps = 0
    step_limit = 0

    def exact_dead(rem, allowed):
        failed = exact_failed.get(rem)
        if failed:
            for old in failed:
                if allowed & ~old == 0:
                    return True
        return False

    def mark_exact_dead(rem, allowed):
        failed = exact_failed.get(rem)
        if not failed:
            exact_failed[rem] = [allowed]
            return
        kept = [old for old in failed if old & ~allowed != 0]
        kept.append(allowed)
        exact_failed[rem] = kept

    def exact_search(rem, budget, unit, unit_sets, allowed):
        if rem == 0:
            return True
        if budget <= 0 or exact_dead(rem, allowed):
            return False
        available = 0
        for s, ib in unit_sets:
            if ib & allowed and s & ~rem == 0:
                available |= ib
        if available.bit_count() < budget:
            mark_exact_dead(rem, allowed)
            return False
        chosen_e = -1
        chosen_count = m + 1
        for e in pivot_order:
            if rem >> e & 1:
                count = (elem_sets[e] & available).bit_count()
                if count < chosen_count:
                    chosen_count = count
                    chosen_e = e
                    if count == 0:
                        break
        if chosen_count == 0:
            mark_exact_dead(rem, allowed)
            return False
        if budget == 1:
            return True

        options = []
        x = elem_sets[chosen_e] & available
        while x:
            b = x & -x
            options.append(b.bit_length() - 1)
            x -= b
        options = sorted(options, reverse=True)
        tried = 0
        for i in options:
            ib = 1 << i
            if exact_search(
                rem & ~sets[i], budget - 1, unit, unit_sets, allowed & ~(tried | ib)
            ):
                return True
            tried |= ib
        mark_exact_dead(rem, allowed)
        return False

    def root_bound(rem):
        lb = root_simple_bound(rem, sets)
        if pack_max > lb:
            lb = pack_max
        return lb

    def search(rem, budget):
        nonlocal search_steps, pivot_tables
        search_steps += 1
        if search_steps > step_limit:
            return None
        if rem == 0:
            return True
        if dead.get(rem, -1) >= budget:
            return False
        need = rem.bit_count()
        gains_all = [s & rem for s in sets]
        sizes = [g.bit_count() for g in gains_all]
        gmax = max(sizes)
        if gmax == need:
            return True
        if need > budget * gmax:
            dead[rem] = budget
            return False
        if budget == 1:
            dead[rem] = budget
            return False

        threshold = need - (budget - 1) * gmax
        if threshold > 1:
            eligible = 0
            for i, z in enumerate(sizes):
                if z >= threshold:
                    eligible |= 1 << i
            chosen_e = -1
            chosen_count = len(sets) + 1
            for e in pivot_order:
                if rem >> e & 1:
                    count = (elem_sets[e] & eligible).bit_count()
                    if count < chosen_count:
                        chosen_count = count
                        chosen_e = e
                        if count == 0:
                            break
            pivot_sets = elem_sets[chosen_e] & eligible
        else:
            if pivot_tables is None:
                built = []
                for shift in (0, 10, 20, 30):
                    table = [-1] * 1024
                    for x in range(1, 1024):
                        b = x & -x
                        e = shift + b.bit_length() - 1
                        old = table[x ^ b]
                        if e < len(pivot_rank) and (
                            old < 0 or pivot_rank[e] < pivot_rank[old]
                        ):
                            table[x] = e
                        else:
                            table[x] = old
                    built.append(table)
                pivot_tables = tuple(built)
            p0 = pivot_tables[0][rem & 1023]
            p1 = pivot_tables[1][(rem >> 10) & 1023]
            p2 = pivot_tables[2][(rem >> 20) & 1023]
            p3 = pivot_tables[3][(rem >> 30) & 1023]
            chosen_e = -1
            for e in (p0, p1, p2, p3):
                if e >= 0 and (chosen_e < 0 or pivot_rank[e] < pivot_rank[chosen_e]):
                    chosen_e = e
            pivot_sets = elem_sets[chosen_e]

        raw = []
        x = pivot_sets
        while x:
            b = x & -x
            raw.append(b.bit_length() - 1)
            x -= b
        raw = sorted(raw, key=lambda i: (sizes[i], active_score[i]), reverse=True)
        branches = []
        for i in raw:
            gain = gains_all[i]
            if any(gain & ~g == 0 for g, _ in branches):
                continue
            branches.append((gain, i))

        for gain, i in branches:
            result = search(rem & ~gain, budget - 1)
            if result:
                return True
            if result is None:
                return None
        dead[rem] = budget
        return False

    root_lb = root_bound(mask)
    if root_lb >= ub:
        return ub
    first_budget = max(1, root_lb)
    budget = first_budget
    while budget < ub:
        found = False
        if mask.bit_count() == budget * sets[0].bit_count():
            unit = sets[0].bit_count()
            unit_sets = [(s, 1 << i) for i, s in enumerate(sets) if s.bit_count() == unit]
            found = exact_search(mask, budget, unit, unit_sets, (1 << m) - 1)
        else:
            if rarity_score is None:
                rarity_score = [0] * m
                for i, s in enumerate(sets):
                    x = s
                    while x:
                        b = x & -x
                        rarity_score[i] += 1000 // elem_sets[
                            b.bit_length() - 1
                        ].bit_count()
                        x -= b
            search_steps = 0
            step_limit = 1500
            active_score = rarity_score
            result = search(mask, budget)
            if result is None:
                beam_ub = None
                if budget + 2 >= ub:
                    if rarity_tables is None:
                        rarity_tables = build_rarity_tables(mask, elem_sets)
                    beam_ub = beam_cover(mask, sets, budget, rarity_tables)
                if beam_ub is not None:
                    if beam_ub < ub:
                        ub = beam_ub
                    if beam_ub <= budget:
                        return beam_ub
                search_steps = 0
                step_limit = 1 << 60
                active_score = rarity_score
                result = search(mask, budget)
            found = bool(result)
        if found:
            return budget
        budget += 1
    return ub


def solve_instance(universe, raw_sets):
    full = (1 << universe) - 1
    union = 0
    for s in raw_sets:
        union |= s
    if union != full:
        return -1
    sets = maximal_sets(raw_sets)
    if sets and sets[0] == full:
        return 1

    answer = 0
    for comp in components(full, sets):
        comp_sets = [s for s in sets if s & comp]
        answer += solve_component(comp, comp_sets)
    return answer


def main():
    input_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    output_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = [n for n in os.listdir(input_dir) if not n.startswith(".")]
    in_name = names[0]
    with open(os.path.join(input_dir, in_name), "rb") as f:
        data = f.read().split()
    pos = 0
    t = int(data[pos])
    pos += 1
    answers = []
    for _ in range(t):
        u = int(data[pos])
        m = int(data[pos + 1])
        pos += 2
        raw_sets = []
        for _ in range(m):
            k = int(data[pos])
            pos += 1
            mask = 0
            for _ in range(k):
                mask |= 1 << int(data[pos])
                pos += 1
            raw_sets.append(mask)
        answers.append(str(solve_instance(u, raw_sets)))
    os.makedirs(output_dir, exist_ok=True)
    out_name = os.path.splitext(in_name)[0] + ".out"
    with open(os.path.join(output_dir, out_name), "wb") as f:
        f.write(("\n".join(answers) + "\n").encode("ascii"))


if __name__ == "__main__":
    main()

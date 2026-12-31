"""Lean row and carry checks for the largest dyadic tasks.

One reusable Lean proof template. Consecutive checks cover exactly [0,r).
The product is split every 512 coefficients and closed with joinLink.
Adapted from BBP_Upper/strip_rows.py.
"""
from pathlib import Path
from minors import array, multiply

ROW_LEMMAS = Path(__file__).with_name('RowChecks.lean.in').read_text('utf8')


def links(s, b, q, E):
    if len(s)+len(b) != 2*E+2:
        raise ValueError("Degree mismatch")
    lines = [
      "private def minor := certAt family21 item.i",
      "private def support := supportAt support21 item.i",
      "private def factor := prodList support",
      "private def left0 : ZL := [lastEntry factor * (minor.U:ℤ)^minor.E]",
      "private def coeff0 := liftB item.coeffs",
      "private def finalCarry : ZL := [lastEntry factor]"]
    carry = [s[-1] * 2**E]
    width = 512
    spans = list(range(0,len(b),width))
    for i, pos in enumerate(spans):
        j = i+1
        suffix = pos+width >= len(b)
        w = 2*E-pos if suffix else width
        z = multiply(s, b[pos:pos+width])
        for k, c in enumerate(carry):
            z[k] += c
        if any(x%q for x in z[:w]):
            raise ValueError("Invalid interval at " + str(pos))
        carry = [x%q for x in z[w:]]
        if suffix:
            if carry != [s[-1]%q]:
                raise ValueError("Invalid terminal carry")
            lines += [f"private theorem link{i} : Link minor.q factor coeff{i} left{i} finalCarry {w} := by",
                      "  apply linkOk", "  decide +kernel"]
        else:
            lines += [f"private def left{j} : ZL := "+array(carry),
                      f"private def coeff{j} := coeff{i}.drop {w}",
                      f"private theorem link{i} : Link minor.q factor (coeff{i}.take {w}) left{i} left{j} {w} := by",
                      "  apply linkOk", "  decide +kernel"]
    prev = f"link{len(spans)-1}"
    for i in reversed(range(len(spans)-1)):
        n = 2*E - spans[i]
        lines += [f"private theorem joined{i} : Link minor.q factor coeff{i} left{i} finalCarry {n} :=",
                  f"  joinLink coeff{i} {width} {n-width} (by decide +kernel) link{i} {prev}"]
        prev = f"joined{i}"
    lines += [f"private theorem productChecked : productTest minor.q minor.U minor.V minor.E support",
              "    (liftB item.coeffs) = true :=",
              f"  productFromLinks (by decide +kernel) (by decide +kernel) {prev}"]
    return lines


def by_rows(tag, E, r, s, b, q):
    rows = max(1, 55000 // (2 * E))
    claim = (f"theorem verify{tag} : jobs{tag}.all "
             "(trial entryBalanced family21 support21) = true := by")
    ns = "RowChecks" + tag
    lines = ["namespace " + ns, '\n' + ROW_LEMMAS,
             f"private def item : TaskData := jobs{tag}[0]",
             "private theorem initialCheck : headerTest item true true = true := by decide +kernel",
             "private theorem firstRows : every (rowAt item) 0 = true := rfl"]
    lines.extend(links(s, b, q, E))
    prev = "firstRows"
    for lo in range(0, r, rows):
        n = min(r - lo, rows)
        lines += [f"private theorem part{lo} : every (fun j => rowAt item ({lo}+j)) {n} = true := by",
                  "  decide +kernel",
                  f"private theorem upto{lo+n} : every (rowAt item) {lo+n} = true :=",
                  f"  appendRows (rowAt item) {lo} {n} {prev} part{lo}"]
        prev = "upto" + str(lo + n)
    lines += [f"theorem allRows : jobs{tag}.all (trial entryBalanced family21 support21) = true :=",
              f"  completeRows item {r} (by decide +kernel) initialCheck productChecked {prev}",
              "end " + ns, "", claim, f"  exact {ns}.allRows", ""]
    return "\n".join(lines).rstrip()

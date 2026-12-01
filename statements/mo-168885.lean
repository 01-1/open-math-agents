import Mathlib

/-!
# d-regular set partitions are counted by Bell numbers

A `d`-regular partition of `{1, ..., n}` is a set partition in which two distinct
elements `x, y` of one block satisfy `d ≤ |x - y|`. The question recalls that these
are counted by the Bell number `B_{n-d+1}`. A set partition of `Fin n` is encoded by
its equivalence relation, i.e. the set of related pairs, which is the kernel of some
function `f : Fin n → Fin n`; the count below is the number of distinct such kernels
among the `d`-regular functions.

Only the explicit finite special cases are formalized: for `d = 2`, `n = 1, ..., 4`
the counts are `B_0, ..., B_3 = 1, 1, 2, 5`, and for `d = 3`, `n = 3, 4`
they are `B_1, B_2 = 1, 2`.

Source: https://mathoverflow.net/questions/168885

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_168885

/-- Number of `d`-regular set partitions of `Fin n`, as distinct sets of related pairs. -/
def regCount (d n : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n → Fin n)).filter
      (fun f => ∀ x y : Fin n, f x = f y → x ≠ y → d ≤ (max x.val y.val - min x.val y.val))).image
    (fun f => (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => f p.1 = f p.2))).card

theorem main :
    (List.range 4).map (fun i => regCount 2 (i + 1)) = [1, 1, 2, 5] ∧
    (List.range 2).map (fun i => regCount 3 (i + 3)) = [1, 2] := by sorry

end OMA.S_mo_168885

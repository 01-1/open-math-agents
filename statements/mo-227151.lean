import Mathlib

/-!
# Generalized Kolakoski sequences Kol(a_1, ..., a_n): the two examples worked out in the question

Kol(a_1, ..., a_n) is the sequence s whose i-th run (counting from 0) consists of the symbol
a_{(i mod n)+1} repeated s_i times (the first run has length s_0 = a_1). For Kol(1,2,3) the
question displays the first 23 terms 1,2,2,3,3,1,1,1,2,2,2,3,1,2,3,3,1,1,2,2,3,3,3 containing
seven 1's, eight 2's and eight 3's; for Kol(2,4) it displays the beginning 2,2,4,4,2,2,2,2,4,4,4,4.

This formalizes only those displayed initial segments and the displayed counts, with the
sequence defined by the run rule above (the list is extended run by run until it is long enough).
The equal-frequency conjecture itself is not formalized.

Source: https://mathoverflow.net/questions/227151

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_227151

/-- One step of the construction: given the alphabet `a` (cycled through), the current prefix `s`
and the index `i` of the next run, append the run of symbol `c = a[i mod n]` and length `s[i]`
(when the run starts at position `i`, i.e. `s[i]` is the first symbol of the run itself, that
length is `c`). -/
def step (a : List ℕ) (st : List ℕ × ℕ) : List ℕ × ℕ :=
  let c := a.getD (st.2 % a.length) 0
  (st.1 ++ List.replicate (if st.2 < st.1.length then st.1.getD st.2 0 else c) c, st.2 + 1)

/-- The first terms of `Kol(a)`: start from the first run (the symbol `a[0]` repeated `a[0]`
times) and perform `k` further run steps. -/
def kol (a : List ℕ) (k : ℕ) : List ℕ :=
  ((step a)^[k] (List.replicate (a.getD 0 0) (a.getD 0 0), 1)).1

theorem main :
    (kol [1, 2, 3] 30).take 23 = [1,2,2,3,3,1,1,1,2,2,2,3,1,2,3,3,1,1,2,2,3,3,3] ∧
    (((kol [1, 2, 3] 30).take 23).count 1 = 7 ∧ ((kol [1, 2, 3] 30).take 23).count 2 = 8 ∧
      ((kol [1, 2, 3] 30).take 23).count 3 = 8) ∧
    (kol [2, 4] 10).take 12 = [2,2,4,4,2,2,2,2,4,4,4,4] := by sorry

end OMA.S_mo_227151

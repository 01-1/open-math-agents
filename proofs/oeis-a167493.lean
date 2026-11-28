import OMAStatements.S_oeis_a167493

namespace OMA.P_oeis_a167493

open OMA.S_oeis_a167493

def it : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | k + 1, n, v => it k (n + 1) (step (n + 1) v)

lemma a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = step (n + 1) (a n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

lemma a_it (k : ℕ) : ∀ n m : ℕ, 1 ≤ n → n + k = m → a m = it k n (a n) := by
  induction k with
  | zero => intro n m _ h; subst h; rfl
  | succ k ih =>
    intro n m hn h
    rw [ih (n + 1) m (by omega) (by omega), a_succ n hn]
    rfl

lemma j (k : ℕ) {n m v w : ℕ} (hn : 1 ≤ n) (hkm : n + k = m)
    (hv : a n = v) (hw : it k n v = w) : a m = w := by
  rw [a_it k n m hn hkm, hv]
  exact hw

lemma v0 : a 1 = 2 := rfl

lemma v1 : a 20001 = 39141 := j 20000 (by omega) rfl v0 (by decide +kernel)
lemma v2 : a 40001 = 78569 := j 20000 (by omega) rfl v1 (by decide +kernel)
lemma v3 : a 60001 = 98569 := j 20000 (by omega) rfl v2 (by decide +kernel)
lemma v4 : a 80001 = 157419 := j 20000 (by omega) rfl v3 (by decide +kernel)
lemma v5 : a 100001 = 177419 := j 20000 (by omega) rfl v4 (by decide +kernel)
lemma v6 : a 120001 = 197419 := j 20000 (by omega) rfl v5 (by decide +kernel)
lemma v7 : a 140001 = 217419 := j 20000 (by omega) rfl v6 (by decide +kernel)
lemma v8 : a 160001 = 314873 := j 20000 (by omega) rfl v7 (by decide +kernel)
lemma v9 : a 180001 = 334873 := j 20000 (by omega) rfl v8 (by decide +kernel)
lemma v10 : a 200001 = 354873 := j 20000 (by omega) rfl v9 (by decide +kernel)
lemma v11 : a 220001 = 374873 := j 20000 (by omega) rfl v10 (by decide +kernel)
lemma v12 : a 240001 = 394873 := j 20000 (by omega) rfl v11 (by decide +kernel)
lemma v13 : a 260001 = 414873 := j 20000 (by omega) rfl v12 (by decide +kernel)
lemma v14 : a 280001 = 434873 := j 20000 (by omega) rfl v13 (by decide +kernel)
lemma v15 : a 300001 = 454873 := j 20000 (by omega) rfl v14 (by decide +kernel)
lemma v16 : a 320001 = 630231 := j 20000 (by omega) rfl v15 (by decide +kernel)
lemma v17 : a 340001 = 650231 := j 20000 (by omega) rfl v16 (by decide +kernel)
lemma v18 : a 360001 = 670231 := j 20000 (by omega) rfl v17 (by decide +kernel)
lemma v19 : a 380001 = 690231 := j 20000 (by omega) rfl v18 (by decide +kernel)
lemma v20 : a 400001 = 710231 := j 20000 (by omega) rfl v19 (by decide +kernel)
lemma v21 : a 420001 = 730231 := j 20000 (by omega) rfl v20 (by decide +kernel)
lemma v22 : a 440001 = 750231 := j 20000 (by omega) rfl v21 (by decide +kernel)
lemma v23 : a 460001 = 770231 := j 20000 (by omega) rfl v22 (by decide +kernel)
lemma v24 : a 480001 = 790231 := j 20000 (by omega) rfl v23 (by decide +kernel)
lemma v25 : a 500001 = 810231 := j 20000 (by omega) rfl v24 (by decide +kernel)
lemma v26 : a 520001 = 830231 := j 20000 (by omega) rfl v25 (by decide +kernel)
lemma v27 : a 540001 = 850231 := j 20000 (by omega) rfl v26 (by decide +kernel)
lemma v28 : a 560001 = 870231 := j 20000 (by omega) rfl v27 (by decide +kernel)
lemma v29 : a 580001 = 890231 := j 20000 (by omega) rfl v28 (by decide +kernel)
lemma v30 : a 600001 = 910231 := j 20000 (by omega) rfl v29 (by decide +kernel)
lemma v31 : a 620001 = 930231 := j 20000 (by omega) rfl v30 (by decide +kernel)
lemma v32 : a 620756 = 1241460 := j 755 (by omega) rfl v31 (by decide +kernel)

lemma vlast : a 620757 = 1241487 := j 1 (by omega) rfl v32 (by decide +kernel)

end OMA.P_oeis_a167493

open OMA.S_oeis_a167493 OMA.P_oeis_a167493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a167493.main) := by
  intro h
  have h1 := h.1 620757 (by norm_num)
  have hd : difference 620757 = 27 := by
    unfold difference
    rw [show 620757 - 1 = 620756 from rfl, vlast, v32]
  rw [hd] at h1
  norm_num at h1

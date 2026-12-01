import OMAStatements.S_mo_47591
import Mathlib

namespace OMA.P_mo_47591

open Matrix

variable {F : Type} [Field F] {n : ℕ}

abbrev Inv2 (F : Type) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  Subgroup.closure {h : GL (Fin n) F | orderOf h = 2}

def P (A : Matrix (Fin n) (Fin n) F) : Prop := ∃ g ∈ Inv2 F n, (g : Matrix (Fin n) (Fin n) F) = A

lemma P_mul {A B : Matrix (Fin n) (Fin n) F} (hA : P A) (hB : P B) : P (A * B) := by
  obtain ⟨g, hg, rfl⟩ := hA
  obtain ⟨h, hh, rfl⟩ := hB
  exact ⟨g * h, Subgroup.mul_mem _ hg hh, rfl⟩

lemma P_one : P (1 : Matrix (Fin n) (Fin n) F) := ⟨1, Subgroup.one_mem _, rfl⟩

lemma P_inv {A : Matrix (Fin n) (Fin n) F} (hA : A * A = 1) : P A := by
  let g : GL (Fin n) F := ⟨A, A, hA, hA⟩
  refine ⟨g, ?_, rfl⟩
  by_cases h1 : g = 1
  · rw [h1]; exact Subgroup.one_mem _
  · apply Subgroup.subset_closure
    show orderOf g = 2
    apply orderOf_eq_prime
    · rw [sq]; exact Units.ext hA
    · exact h1

lemma P_transvection (i j : Fin n) (hij : i ≠ j) (c : F) : P (transvection i j c) := by
  let d : Fin n → F := fun k => if k = j then -1 else 1
  have hdd : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k; simp only [d]; split_ifs <;> simp
  have hPN : diagonal d * single i j c = single i j c := by
    ext a b
    rw [diagonal_mul]
    by_cases ha : a = i
    · subst ha; simp [d, hij]
    · simp [d, Ne.symm ha]
  have hNP : single i j c * diagonal d = - single i j c := by
    ext a b
    rw [mul_diagonal, Matrix.neg_apply]
    by_cases hb : b = j
    · subst hb; simp [d]
    · simp [d, hb, Ne.symm hb]
  have hNN : single i j c * single i j c = 0 := by simp [hij.symm]
  have h1 : P (diagonal d) := P_inv hdd
  have h2 : P (diagonal d * transvection i j c) := by
    apply P_inv
    rw [transvection, Matrix.mul_add, Matrix.mul_one, hPN, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hdd, hPN, hNP, hNN]
    abel
  have := P_mul h1 h2
  rwa [← Matrix.mul_assoc, hdd, Matrix.one_mul] at this

lemma P_pair (i j : Fin n) (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    P (diagonal (fun x => if x = i then a else if x = j then a⁻¹ else 1)) := by
  set e : Fin n → F := fun x => if x = i then a else if x = j then a⁻¹ else 1 with he
  have hS : swap F i j * swap F i j = 1 := swap_mul_self i j
  have hSE : (swap F i j * diagonal e) * (swap F i j * diagonal e) = 1 := by
    ext r s
    rw [Matrix.mul_assoc]
    by_cases hri : r = i
    · subst hri
      rw [swap_mul_apply_left, diagonal_mul, swap_mul_apply_right]
      simp only [diagonal_apply, one_apply, e]
      split_ifs <;> simp_all
    · by_cases hrj : r = j
      · subst hrj
        rw [swap_mul_apply_right, diagonal_mul, swap_mul_apply_left]
        simp only [diagonal_apply, one_apply, e]
        split_ifs <;> simp_all
      · rw [swap_mul_of_ne hri hrj, diagonal_mul, swap_mul_of_ne hri hrj]
        simp only [diagonal_apply, one_apply, e]
        split_ifs <;> simp_all
  have := P_mul (P_inv hS) (P_inv hSE)
  rwa [← Matrix.mul_assoc, hS, Matrix.one_mul] at this

lemma P_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Fin n → F)
    (hf : ∀ k ∈ s, P (diagonal (f k))) : P (diagonal (∏ k ∈ s, f k)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    show P (diagonal (fun _ => 1))
    rw [diagonal_one]; exact P_one
  | insert a s ha ih =>
    have h : diagonal (f a * ∏ x ∈ s, f x) = diagonal (f a) * diagonal (∏ x ∈ s, f x) :=
      (diagonal_mul_diagonal _ _).symm
    rw [Finset.prod_insert ha, h]
    exact P_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

lemma P_diag (D : Fin n → F) (hD : (∏ k, D k) = 1 ∨ (∏ k, D k) = -1) : P (diagonal D) := by
  cases n with
  | zero =>
    have : diagonal D = 1 := by ext a; exact a.elim0
    rw [this]; exact P_one
  | succ m =>
    have hne : ∀ k, D k ≠ 0 := by
      intro k hk
      have : (∏ k, D k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
      rcases hD with h | h <;> rw [this] at h <;> norm_num at h
    set p := ∏ k, D k with hp
    let D' : Fin (m + 1) → F := fun x => if x = 0 then p else 1
    let e : Fin (m + 1) → Fin (m + 1) → F :=
      fun k x => if x = k then D k else if x = 0 then (D k)⁻¹ else 1
    have hdecomp : D = D' * ∏ k ∈ Finset.univ.erase 0, e k := by
      funext x
      rw [Pi.mul_apply, Finset.prod_apply]
      by_cases hx : x = 0
      · subst hx
        have : ∀ k ∈ Finset.univ.erase (0 : Fin (m + 1)), e k 0 = (D k)⁻¹ := by
          intro k hk
          have hk0 : (0 : Fin (m + 1)) ≠ k := (Finset.ne_of_mem_erase hk).symm
          simp [e, hk0]
        rw [Finset.prod_congr rfl this]
        simp only [D', if_pos rfl, hp]
        rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ 0), Finset.prod_inv_distrib,
          mul_assoc, mul_inv_cancel₀, mul_one]
        exact Finset.prod_ne_zero_iff.mpr (fun k _ => hne k)
      · have : ∀ k ∈ Finset.univ.erase (0 : Fin (m + 1)), e k x = if x = k then D k else 1 := by
          intro k hk
          simp [e, hx]
        rw [Finset.prod_congr rfl this, Finset.prod_ite_eq]
        simp [D', hx]
    have hdiag : diagonal D = diagonal D' * diagonal (∏ k ∈ Finset.univ.erase 0, e k) := by
      rw [hdecomp]; exact (diagonal_mul_diagonal _ _).symm
    rw [hdiag]
    apply P_mul
    · apply P_inv
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext x; simp only [D']
      split_ifs
      · rcases hD with h | h <;> rw [h] <;> norm_num
      · simp
    · apply P_prod
      intro k hk
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      exact P_pair k 0 hk0 (D k) (hne k)

end OMA.P_mo_47591

open OMA.P_mo_47591 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_47591.main := by
  intro F _ n g
  constructor
  · intro hg
    let H : Subgroup (GL (Fin n) F) :=
      { carrier := {h | Matrix.det (h : Matrix (Fin n) (Fin n) F) = 1 ∨
          Matrix.det (h : Matrix (Fin n) (Fin n) F) = -1}
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, Units.val_mul, det_mul] at ha hb ⊢
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> norm_num
        one_mem' := by simp
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have h1 : Matrix.det ((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
              Matrix.det (a : Matrix (Fin n) (Fin n) F) = 1 := by
            rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
          rcases ha with ha | ha <;> rw [ha] at h1
          · left; simpa using h1
          · right; linear_combination -h1 }
    have hsub : Inv2 F n ≤ H := by
      rw [Subgroup.closure_le]
      intro h hh
      have h2 : h ^ 2 = 1 := by rw [← hh]; exact pow_orderOf_eq_one h
      have : Matrix.det (h : Matrix (Fin n) (Fin n) F) ^ 2 = 1 := by
        rw [← det_pow, ← Units.val_pow_eq_pow_val, h2, Units.val_one, det_one]
      exact sq_eq_one_iff.mp this
    exact hsub hg
  · intro hdet
    have : P (g : Matrix (Fin n) (Fin n) F) := by
      apply diagonal_transvection_induction P
      · intro D hD
        apply P_diag
        rw [det_diagonal] at hD
        rw [hD]; exact hdet
      · intro t
        exact P_transvection t.i t.j t.hij t.c
      · intro A B hA hB; exact P_mul hA hB
    obtain ⟨h, hh, he⟩ := this
    have : h = g := Units.ext he
    exact this ▸ hh

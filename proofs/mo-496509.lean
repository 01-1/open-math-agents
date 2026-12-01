import OMAStatements.S_mo_496509

namespace OMA.X_mo_496509

open OMA.S_mo_496509

def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

theorem weight_two {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :
    2 * weight l b x = m - ∑ i, chi (b i) * chi (l i x) := by
  unfold weight
  rw [Finset.mul_sum]
  have : (m : ℤ) = ∑ _i : Fin m, (1 : ℤ) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← chi_add, add_comm (b i)]
  generalize l i x + b i = a
  fin_cases a <;> decide

theorem sum_chi {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (h : V →ₗ[ZMod 2] ZMod 2) (hh : h ≠ 0) : ∑ x, chi (h x) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, h v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (LinearMap.ext hc)
  have hv1 : h v = 1 := by
    generalize h v = a at hv
    fin_cases a
    · exact absurd rfl hv
    · rfl
  have e : ∑ x, chi (h x) = ∑ x, chi (h (x + v)) :=
    (Equiv.sum_comp (Equiv.addRight v) (fun x => chi (h x))).symm
  have e2 : ∀ x, chi (h (x + v)) = - chi (h x) := by
    intro x
    rw [map_add, hv1, chi_add]
    simp [chi]
  simp only [e2, Finset.sum_neg_distrib] at e
  linarith

theorem sum_chi_lin {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (f g : V →ₗ[ZMod 2] ZMod 2) :
    ∑ x, chi (f x) * chi (g x) = if g = f then (Fintype.card V : ℤ) else 0 := by
  have : ∀ x, chi (f x) * chi (g x) = chi ((f + g) x) := by
    intro x; rw [LinearMap.add_apply, chi_add]
  simp only [this]
  split_ifs with hgf
  · subst hgf
    have : ∀ x, (g + g) x = 0 := by
      intro x
      rw [LinearMap.add_apply]
      generalize g x = a
      fin_cases a <;> decide
    simp [this, chi]
  · apply sum_chi
    intro h0
    apply hgf
    ext x
    have := congrArg (fun F => F x) h0
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
    have h2 : f x = - g x := eq_neg_of_add_eq_zero_left this
    rw [h2]
    exact (by decide : ∀ a : ZMod 2, a = -a) _

theorem signed_eq {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    (f : V →ₗ[ZMod 2] ZMod 2) :
    ∑ x, chi (f x) * ∑ i, chi (b i) * chi (l i x) =
      (Fintype.card V : ℤ) * signedMultiplicity l b f := by
  classical
  calc ∑ x, chi (f x) * ∑ i, chi (b i) * chi (l i x)
      = ∑ i, chi (b i) * ∑ x, chi (f x) * chi (l i x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ i, chi (b i) * (if l i = f then (Fintype.card V : ℤ) else 0) := by
        simp only [sum_chi_lin]
    _ = (Fintype.card V : ℤ) * signedMultiplicity l b f := by
        unfold signedMultiplicity
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [chi, *]

theorem expand {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    (S : Finset (V →ₗ[ZMod 2] ZMod 2)) (hS : ∀ i, l i ∈ S) (x : V) :
    ∑ i, chi (b i) * chi (l i x) = ∑ f ∈ S, signedMultiplicity l b f * chi (f x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := l)
    (fun i _ => hS i)]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold signedMultiplicity
  rw [Finset.sum_mul]
  refine Finset.sum_congr (by congr) fun i hi => ?_
  rw [Finset.mem_filter] at hi
  rw [hi.2]
  split_ifs <;> simp [chi, *]

end OMA.X_mo_496509

open OMA.X_mo_496509 in
theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  classical
  intro V _ _ _ m l₀ l₁ b₀ b₁
  constructor
  · intro h f
    have hx : ∀ x, ∑ i, chi (b₀ i) * chi (l₀ i x) = ∑ i, chi (b₁ i) * chi (l₁ i x) := by
      intro x
      have e0 := weight_two l₀ b₀ x
      have e1 := weight_two l₁ b₁ x
      rw [h x] at e0
      linarith
    have e0 := signed_eq l₀ b₀ f
    have e1 := signed_eq l₁ b₁ f
    simp only [hx] at e0
    rw [e0] at e1
    have hc : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    exact (mul_left_cancel₀ hc.ne' e1)
  · intro h x
    let S := Finset.univ.image l₀ ∪ Finset.univ.image l₁
    have e0 := weight_two l₀ b₀ x
    have e1 := weight_two l₁ b₁ x
    rw [expand l₀ b₀ S (fun i => by simp [S]) x] at e0
    rw [expand l₁ b₁ S (fun i => by simp [S]) x] at e1
    simp only [h] at e0
    linarith

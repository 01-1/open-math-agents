import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R4.H1.R11

The Gowers cube-sum recursion with two directions peeled off. Write D_a f (z) = f z * f (z + a)
for the multiplicative derivative and cube_n(f) for the cube sum with n directions.

* Splitting the first coordinate of h : Fin (n + 1) -> F and of omega : Fin (n + 1) -> Bool
  (Fin.consEquiv) gives cube_(n+1)(f) = sum_a cube_n(D_a f).
* Applying this twice, cube_(s+2)(f) = sum_a sum_b cube_s(D_b (D_a f)), and
  D_b (D_a f) (z) = f z * f (z + a) * f (z + b) * f (z + a + b).
* The product over tau : Fin s -> Bool of this four-fold product is the product of the four
  products, and reordering the finite sums gives the statement.
-/

namespace CubeRec

open Finset

variable {F : Type*} [Field F] [Fintype F]

/-- Multiplicative derivative. -/
def D (t : F) (f : F → ℝ) : F → ℝ := fun z => f z * f (z + t)

/-- The cube sum with one more direction is the sum over that direction of the cube sum of
the multiplicative derivative. -/
lemma cube_succ (t : ℕ) (f : F → ℝ) :
    ∑ x, ∑ H : Fin (t + 1) → F, ∏ ω : Fin (t + 1) → Bool,
        f (x + ∑ j, if ω j then H j else 0) =
      ∑ h₀, ∑ x, ∑ h : Fin t → F, ∏ ω : Fin t → Bool,
        D h₀ f (x + ∑ j, if ω j then h j else 0) := by
  have hprod : ∀ (x h₀ : F) (h : Fin t → F),
      ∏ ω : Fin (t + 1) → Bool,
        f (x + ∑ j, if ω j then (Fin.cons h₀ h : Fin (t + 1) → F) j else 0) =
      ∏ ω : Fin t → Bool, D h₀ f (x + ∑ j, if ω j then h j else 0) := by
    intro x h₀ h
    rw [← (Fin.consEquiv fun _ => Bool).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      if_true, Bool.false_eq_true, if_false, zero_add]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    unfold D
    rw [mul_comm]
    congr 2
    ring
  calc ∑ x, ∑ H : Fin (t + 1) → F, ∏ ω : Fin (t + 1) → Bool,
        f (x + ∑ j, if ω j then H j else 0)
      = ∑ x, ∑ h₀, ∑ h : Fin t → F, ∏ ω : Fin (t + 1) → Bool,
          f (x + ∑ j, if ω j then (Fin.cons h₀ h : Fin (t + 1) → F) j else 0) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← (Fin.consEquiv fun _ => F).sum_comp, Fintype.sum_prod_type]
        rfl
    _ = ∑ x, ∑ h₀, ∑ h : Fin t → F, ∏ ω : Fin t → Bool,
          D h₀ f (x + ∑ j, if ω j then h j else 0) := by
        simp_rw [hprod]
    _ = _ := sum_comm

/-- The product over the cube of a second derivative splits into four products. -/
lemma prod_DD {s : ℕ} (f : F → ℝ) (a b x : F) (t : Fin s → F) :
    ∏ τ : Fin s → Bool, D b (D a f) (x + ∑ m, if τ m then t m else 0) =
      (∏ τ : Fin s → Bool, f (x + ∑ m, if τ m then t m else 0)) *
      (∏ τ : Fin s → Bool, f (x + a + ∑ m, if τ m then t m else 0)) *
      (∏ τ : Fin s → Bool, f (x + b + ∑ m, if τ m then t m else 0)) *
      (∏ τ : Fin s → Bool, f (x + a + b + ∑ m, if τ m then t m else 0)) := by
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  generalize (∑ m, if τ m then t m else 0) = σ
  simp only [D]
  have e1 : x + σ + a = x + a + σ := add_right_comm _ _ _
  have e2 : x + σ + b = x + b + σ := add_right_comm _ _ _
  have e3 : x + b + σ + a = x + a + b + σ := by ring
  rw [e1, e2, e3]
  ring

/-- Reordering a four-fold finite sum. -/
lemma sum_reorder {A B : Type*} [Fintype A] [Fintype B] (K : A → A → A → B → ℝ) :
    ∑ a, ∑ b, ∑ x, ∑ t, K a b x t = ∑ t, ∑ x, ∑ a, ∑ b, K a b x t := by
  calc ∑ a, ∑ b, ∑ x, ∑ t, K a b x t
      = ∑ a, ∑ b, ∑ t, ∑ x, K a b x t :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a, ∑ t, ∑ b, ∑ x, K a b x t := sum_congr rfl fun a _ => sum_comm
    _ = ∑ t, ∑ a, ∑ b, ∑ x, K a b x t := sum_comm
    _ = ∑ t, ∑ a, ∑ x, ∑ b, K a b x t :=
        sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ t, ∑ x, ∑ a, ∑ b, K a b x t := sum_congr rfl fun t _ => sum_comm

/-- The cube sum with `s + 2` directions as a sum of `U^2` sums of `s`-fold derivatives. -/
theorem cube_add_two (s : ℕ) (f : F → ℝ) :
    ∑ x, ∑ h : Fin (s + 2) → F, ∏ ω : Fin (s + 2) → Bool,
        f (x + ∑ m : Fin (s + 2), if ω m then h m else 0) =
      ∑ t : Fin s → F, ∑ x, ∑ h₁, ∑ h₂,
        (∏ τ : Fin s → Bool, f (x + ∑ m : Fin s, if τ m then t m else 0)) *
        (∏ τ : Fin s → Bool, f (x + h₁ + ∑ m : Fin s, if τ m then t m else 0)) *
        (∏ τ : Fin s → Bool, f (x + h₂ + ∑ m : Fin s, if τ m then t m else 0)) *
        (∏ τ : Fin s → Bool, f (x + h₁ + h₂ + ∑ m : Fin s, if τ m then t m else 0)) := by
  refine (cube_succ (s + 1) f).trans ?_
  refine (sum_congr rfl fun a _ => cube_succ s (D a f)).trans ?_
  refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun t _ => prod_DD f a b x t).trans ?_
  exact sum_reorder _

end CubeRec

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11.H1 :=
  fun s _ _ f => CubeRec.cube_add_two s f

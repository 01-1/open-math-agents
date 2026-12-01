import Mathlib
/-! # Continuity of the Leray projection on the three-torus
https://mathoverflow.net/questions/461100

We use the real Fourier-coordinate presentation of the smooth torus fields: the real and imaginary parts of the coefficients are even and odd respectively, and both are rapidly decreasing. The weighted uniform coefficient bounds are the usual equivalent Fourier seminorm presentation of the smooth Fréchet topology. -/
namespace OMA.S_mo_461100
noncomputable section
abbrev K := Fin 3 → ℤ
abbrev V := EuclideanSpace ℝ (Fin 3)
def wave (k : K) : V := WithLp.toLp 2 (fun i => (k i : ℝ))
def weight (m : ℕ) (k : K) : ℝ := (1 + ‖wave k‖)^m
structure Field where
  c : Bool → K → V
  reality : ∀ b k, c b (-k) = (if b then (-1 : ℝ) else 1) • c b k
  rapid : ∀ m, ∃ C : ℝ, ∀ b k, weight m k * ‖c b k‖ ≤ C
/-- A basic closed seminorm ball about a field (strictly smaller radii give a neighborhood basis). -/
def Near (m : ℕ) (r : ℝ) (f g : Field) := ∀ b k, weight m k * ‖f.c b k - g.c b k‖ ≤ r
/-- Fourier Helmholtz equations: the output is mean-free and transverse, and the removed part is longitudinal away from the constant mode. -/
def Leray (P : Field → Field) := ∀ f b, (P f).c b 0 = 0 ∧ ∀ k : K, k ≠ 0 → inner ℝ ((P f).c b k) (wave k) = 0 ∧ ∃ t : ℝ, f.c b k - (P f).c b k = t • wave k
theorem main : ∀ P : Field → Field, Leray P → ∀ f m ε, 0 < ε → ∃ n δ, 0 < δ ∧ ∀ g, Near n δ g f → Near m ε (P g) (P f) := by sorry
end
end OMA.S_mo_461100

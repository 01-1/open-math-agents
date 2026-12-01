import Mathlib
/-! # Flatness equivalence
https://mathoverflow.net/questions/336193

Pointwise in an arbitrary coordinate chart and local H-orthonormal frame. Forms are given by their coefficients in the coordinate coframe; `v,w` below index coordinate directions. -/
noncomputable section
namespace OMA.S_mo_336193
abbrev X (d : ℕ) := Fin d → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Form (d n : ℕ) := Fin d → X d → Mat n
def partialM {d n} (A : X d → Mat n) (x : X d) (v : Fin d) : Mat n := fun i j => fderiv ℝ (fun y => A y i j) x (Pi.single v 1)
def extD {d n} (A : Form d n) (x : X d) (v w : Fin d) := partialM (A w) x v - partialM (A v) x w
def mcomm {n} (a b : Mat n) := a*b-b*a
def curv {d n} (A : Form d n) (x : X d) (v w : Fin d) := extD A x v w + mcomm (A v x) (A w x)
def covD {d n} (U P : Form d n) (x : X d) (v w : Fin d) := extD P x v w + mcomm (U v x) (P w x) - mcomm (U w x) (P v x)
theorem main : ∀ {d n} (O : Set (X d)), IsOpen O → ∀ (U P : Form d n),
  (∀ v i j, DifferentiableOn ℝ (fun y => U v y i j) O) →
  (∀ v i j, DifferentiableOn ℝ (fun y => P v y i j) O) →
  (∀ v y, y ∈ O → (U v y).conjTranspose = -U v y) →
  (∀ v y, y ∈ O → (P v y).conjTranspose = P v y) → ∀ x ∈ O,
  (∀ v w, curv (U+P) x v w = 0) ↔
  (∀ v w, curv U x v w + mcomm (P v x) (P w x) = 0) ∧ (∀ v w, covD U P x v w = 0) := by sorry
end OMA.S_mo_336193

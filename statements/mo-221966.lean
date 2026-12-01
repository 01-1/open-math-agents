import Mathlib
/-! # Is there a nice form for the Frobenius characteristic of a border shape character?
https://mathoverflow.net/questions/221966

Use cumulative row lengths `p` of a ribbon. By Jacobi–Trudi its characteristic is the determinant of `jt` with `h` the complete homogeneous functions. The universal expansion sums over the keep/erase choices for the internal row boundaries. Erasing a boundary contributes a minus sign; each maximal merged block contributes h of its length.
-/
namespace OMA.S_mo_221966
variable {R : Type*} [CommRing R]
def jt {n : ℕ} (h : ℕ → R) (p : Fin (n+1) → ℕ) : Matrix (Fin n) (Fin n) R := fun i j => if i ≤ j then h (p j.succ - p i.castSucc) else if i.val = j.val+1 then 1 else 0

def merge {n : ℕ} (p : Fin (n+3) → ℕ) : Fin (n+2) → ℕ := Fin.cons (p 0) (fun i => p i.succ.succ)

/-- Bit strings (nested pairs), one bit per internal row boundary. -/
def Cuts : ℕ → Type
| 0 => PUnit
| n+1 => Bool × Cuts n
instance (n : ℕ) : Fintype (Cuts n) := by induction n with | zero => exact inferInstanceAs (Fintype PUnit) | succ n ih => exact inferInstanceAs (Fintype (Bool × Cuts n))
def term (h : ℕ → R) : (n : ℕ) → (Fin (n+2) → ℕ) → Cuts n → R
| 0,p,_ => h (p 1 - p 0)
| n+1,p,(true,c) => h (p 1 - p 0) * term h n (fun i => p i.succ) c
| n+1,p,(false,c) => -term h n (merge p) c

theorem main : ∀ (h : ℕ → R) (n : ℕ) (p : Fin (n+2) → ℕ), StrictMono p → (jt h p).det = ∑ c, term h n p c := by sorry
end OMA.S_mo_221966

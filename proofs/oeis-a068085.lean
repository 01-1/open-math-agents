import OMAStatements.S_oeis_a068085

-- Problem: A068085: Numbers k such that k and 10*k are both triangular numbers.
-- Credit: @sobrien032

/-!
# The recurrence for OEIS A068085

Harvey P. Dale conjectured this recurrence for triangular numbers whose tenfold
multiples are triangular. Vladimir Pletser derives the underlying recurrence in
*Using Pell equation solutions to find all triangular numbers multiple of other
triangular numbers* (2026), Table 6 with `s = 3`. DOI 10.30538/oms2026.0299.

The proof enumerates all pairs of triangular indices by descent. Advancing any
one of the three orbits twice yields the same affine recurrence. Subtracting it
at consecutive indices gives Dale's homogeneous recurrence.
-/

namespace A068085Proof

/-- Advance a pair of triangular indices by the Pell unit (19 + 6√10). -/
def up (p : ℤ × ℤ) : ℤ × ℤ :=
  (19*p.1 + 60*p.2 + 39, 6*p.1 + 19*p.2 + 12)

/-- Interleave the three forward orbits of the reduced solutions. -/
def pt : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (4, 1)
  | 2 => (20, 6)
  | n + 3 => up (pt n)

@[simp] theorem pt_zero : pt 0 = (0, 0) := rfl
@[simp] theorem pt_one : pt 1 = (4, 1) := rfl
@[simp] theorem pt_two : pt 2 = (20, 6) := rfl
@[simp] theorem pt_step (n : ℕ) : pt (n + 3) = up (pt n) := rfl

def val (n : ℕ) : ℕ := (pt n).2.toNat * ((pt n).2.toNat + 1) / 2

end A068085Proof

namespace A068085Proof

private theorem small_cover (u t : ℤ) (hu : 0 ≤ u) (ht : 0 ≤ t) (hlt : t < 12)
    (h : u*(u+1)=10*t*(t+1)) : ∃ n : ℕ, pt n=(u,t) := by
  have ub : u<36 := by
    by_contra! h36
    have p := mul_nonneg (show 0≤u-36 by omega) (show 0≤u+37 by omega)
    have q := mul_nonneg (show 0≤11-t by omega) (show 0≤t+12 by omega)
    nlinarith only [p,q,h]
  have table : ∀ i : Fin 36, ∀ j : Fin 12,
      (i.val : ℤ)*(i.val+1)=10*(j.val : ℤ)*(j.val+1) →
      ((i.val : ℤ)=0 ∧ (j.val : ℤ)=0) ∨ ((i.val : ℤ)=4 ∧ (j.val : ℤ)=1) ∨
        ((i.val : ℤ)=20 ∧ (j.val : ℤ)=6) := by decide
  have rows := table ⟨u.toNat,by omega⟩ ⟨t.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg ht] at rows
  rcases rows h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem descent_bounds (u t : ℤ) (hu : 0≤u) (ht : 12≤t)
    (h : u*(u+1)=10*t*(t+1)) :
    0≤19*u-60*t-21 ∧ 0≤19*t-6*u+6 ∧ 19*t-6*u+6<t := by
  let X := 2*u+1
  let Y := 2*t+1
  have hx : 0<X := by dsimp [X]; omega
  have hy : 25≤Y := by dsimp [Y]; omega
  have hy2 : 625≤Y^2 := by nlinarith only [sq_nonneg (Y-25),hy]
  have pell : X^2=10*Y^2-9 := by dsimp [X,Y]; nlinarith only [h]
  have hp : 60*Y<19*X := by
    by_contra! hh
    have hp := mul_nonneg (show 0≤60*Y-19*X by omega) (show 0≤60*Y+19*X by omega)
    nlinarith only [hp,pell,hy2]
  have hq : 6*X<19*Y := by
    by_contra! hh
    have hq := mul_nonneg (show 0≤6*X-19*Y by omega) (show 0≤6*X+19*Y by omega)
    nlinarith only [hq,pell,hy2]
  have hr : 3*Y<X := by
    by_contra! hh
    have hr := mul_nonneg (show 0≤3*Y-X by omega) (show 0≤3*Y+X by omega)
    nlinarith only [hr,pell,hy2]
  dsimp [X,Y] at hp hq hr
  omega

theorem cover (u t : ℤ) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (h : u*(u+1) = 10*t*(t+1)) : ∃ n : ℕ, pt n = (u,t) := by
  suffices ∀ k : ℕ, ∀ a b : ℤ, b.toNat=k → 0≤a → 0≤b →
      a*(a+1)=10*b*(b+1) → ∃ n : ℕ, pt n=(a,b) from this t.toNat u t rfl hu ht h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b hbk ha hb hab
    by_cases hlarge : 12≤b
    · let c := 19*a-60*b-21
      let d := 19*b-6*a+6
      obtain ⟨hc,hd,hdb⟩ := descent_bounds a b ha hlarge hab
      have hrel : c*(c+1)=10*d*(d+1) := by dsimp [c,d]; linear_combination hab
      have hsmall : d.toNat<k := by dsimp [d]; omega
      obtain ⟨n, hn⟩ := ih d.toNat hsmall c d rfl hc hd hrel
      refine ⟨n+3, ?_⟩
      rw [pt_step,hn]
      dsimp [up,c,d]
      congr 1 <;> ring
    · exact small_cover a b ha hb (by omega) hab

end A068085Proof

namespace A068085Proof

open OMA.S_oeis_a068085

theorem pt_nonneg : ∀ n : ℕ, 0 ≤ (pt n).1 ∧ 0 ≤ (pt n).2
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    obtain ⟨hx, hy⟩ := pt_nonneg n
    simp only [pt_step, up]
    constructor <;> omega

private theorem pt_growth : ∀ n : ℕ,
    (pt n).1 < (pt (n+1)).1 ∧ (pt n).2 < (pt (n+1)).2
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    obtain ⟨hx, hy⟩ := pt_growth n
    change (up (pt n)).1 < (up (pt (n+1))).1 ∧ (up (pt n)).2 < (up (pt (n+1))).2
    simp only [up]
    constructor <;> omega

theorem val_strict : StrictMono val := by
  have tri : StrictMono (fun t : ℕ => t * (t+1) / 2) := by
    apply strictMono_nat_of_lt_succ
    intro t
    change t * (t+1) / 2 < (t+1) * (t+1+1) / 2
    rw [show (t+1) * (t+1+1) = t * (t+1) + 2*(t+1) by ring]
    omega
  apply strictMono_nat_of_lt_succ
  intro n
  apply tri
  have h := (pt_growth n).2
  have h0 := (pt_nonneg n).2
  omega

theorem enum_eq
    (h : ∀ k : ℕ, (triangular k ∧ triangular (10*k)) ↔ k ∈ Set.range val) :
    ∀ n : ℕ, a n = (val n : ℤ) := by
  let P := fun k => triangular k ∧ triangular (10*k)
  have hv (m : ℕ) : P (val m) := (h _).mpr ⟨m,rfl⟩
  have hinf : (Set.ofPred P).Infinite :=
    Set.infinite_of_injective_forall_mem val_strict.injective hv
  intro n
  have hcomp := Nat.nth_comp_of_strictMono (p := P) (n := n) val_strict
    (fun k hk => (h k).mp hk) (fun hf => (hinf hf).elim)
  rw [Nat.nth_of_forall (fun m _ => hv m)] at hcomp
  exact congrArg (fun j : ℕ => (j : ℤ)) hcomp.symm

end A068085Proof

namespace A068085Proof

def valid (p : ℤ × ℤ) : Prop := p.1 * (p.1 + 1) = 10 * p.2 * (p.2 + 1)

theorem up_valid (p : ℤ × ℤ) (hp : valid p) : valid (up p) := by
  unfold valid at *
  dsimp [up]
  linear_combination hp

theorem pt_valid : ∀ n : ℕ, valid (pt n)
  | 0 | 1 | 2 => by norm_num [valid]
  | n + 3 => up_valid (pt n) (pt_valid n)

theorem val_double (n : ℕ) :
    (pt n).2.toNat * ((pt n).2.toNat + 1) = 2 * val n := by
  unfold val
  rw [Nat.mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one _)]

theorem val_double_int (n : ℕ) (hn : 0 ≤ (pt n).2) :
    (pt n).2 * ((pt n).2 + 1) = 2 * (val n : ℤ) := by
  have h : ((pt n).2.toNat : ℤ) * (((pt n).2.toNat : ℤ) + 1) = 2 * (val n : ℤ) := by
    exact_mod_cast val_double n
  simpa only [Int.toNat_of_nonneg hn] using h

theorem range_iff
    (hc : ∀ u t : ℤ, 0 ≤ u → 0 ≤ t → u*(u+1) = 10*t*(t+1) →
      ∃ n : ℕ, pt n = (u,t))
    (hn : ∀ n : ℕ, 0 ≤ (pt n).1 ∧ 0 ≤ (pt n).2) (k : ℕ) :
    (OMA.S_oeis_a068085.triangular k ∧ OMA.S_oeis_a068085.triangular (10*k)) ↔
      k ∈ Set.range val := by
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨u, hu⟩⟩
    have htu : u * (u + 1) = 10 * t * (t + 1) := by
      rw [mul_assoc 10, ht, hu]
      omega
    obtain ⟨n, h⟩ := hc u t (by positivity) (by positivity) (by exact_mod_cast htu)
    refine ⟨n, ?_⟩
    simp [val, h, ht]
  · rintro ⟨n, rfl⟩
    have hvalid := pt_valid n
    unfold valid at hvalid
    have hu : ((pt n).1.toNat : ℤ) = (pt n).1 := Int.toNat_of_nonneg (hn n).1
    have ht : ((pt n).2.toNat : ℤ) = (pt n).2 := Int.toNat_of_nonneg (hn n).2
    have h : (pt n).1.toNat * ((pt n).1.toNat + 1) =
        10 * ((pt n).2.toNat * ((pt n).2.toNat + 1)) := by
      rw [mul_assoc 10, ← hu, ← ht] at hvalid
      exact_mod_cast hvalid
    refine ⟨⟨(pt n).2.toNat, val_double n⟩, ⟨(pt n).1.toNat, ?_⟩⟩
    rw [h, val_double]
    omega

/-- Twice applying the Pell unit gives the affine recurrence for triangular values. -/
theorem orbit_identity (p : ℤ × ℤ) (hp : valid p) :
    (up (up p)).2 * ((up (up p)).2 + 1) =
      1442 * ((up p).2 * ((up p).2 + 1)) - p.2 * (p.2 + 1) + 198 := by
  unfold valid at hp
  dsimp [up]
  linear_combination 72 * hp

theorem val_six (hn : ∀ n : ℕ, 0 ≤ (pt n).2) (n : ℕ) :
    (val (n+6) : ℤ) = 1442 * (val (n+3) : ℤ) - (val n : ℤ) + 99 := by
  have h := orbit_identity (pt n) (pt_valid n)
  change (pt (n+6)).2 * ((pt (n+6)).2+1) =
    1442 * ((pt (n+3)).2 * ((pt (n+3)).2+1)) - (pt n).2 * ((pt n).2+1) + 198 at h
  rw [val_double_int _ (hn _), val_double_int _ (hn _), val_double_int _ (hn _)] at h
  linarith

end A068085Proof

open A068085Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a068085.main := by
  intro n
  have ha := enum_eq (range_iff cover pt_nonneg)
  simp only [ha]
  have hs := val_six (fun j => (pt_nonneg j).2) n
  have ht := val_six (fun j => (pt_nonneg j).2) (n+1)
  change (val (n+7) : ℤ) = 1442 * (val (n+4) : ℤ) - (val (n+1) : ℤ) + 99 at ht
  linarith

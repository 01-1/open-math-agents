import OMAStatements.S_mo_484780
import Mathlib

open Set
open Real
private def d (n : ℕ) : ℤ := if n.Prime then 2 else -2
private def k : ℕ → ℤ
| 0 => 0
| n+1 => 8*k n + d n
private def I (n : ℕ) := Icc (((k (n+1) : ℝ)-1/2)/8^(n+1)) (((k (n+1) : ℝ)+1/2)/8^(n+1))
private theorem nest (n : ℕ) : I (n+1) ⊆ I n := by
  intro x hx
  obtain ⟨h,j⟩ := hx
  change _ / (8:ℝ)^((n+1)+1) ≤ x at h
  change x ≤ _ / (8:ℝ)^((n+1)+1) at j
  rw [div_le_iff₀ (by positivity), pow_succ] at h
  rw [le_div_iff₀ (by positivity), pow_succ] at j
  rw [k] at h j
  push_cast at h j
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    unfold d at h
    split at h <;> norm_num at h <;> linarith
  · apply (le_div_iff₀ (by positivity)).2
    unfold d at j
    split at j <;> norm_num at j <;> linarith

private theorem coding : ∃ c : ℝ, ∀ n : ℕ, 0 ≤ sin (2*Real.pi*c*8^n) ↔ n.Prime := by
  have anti : Antitone I := antitone_nat_of_succ_le nest
  obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed I anti.directed_ge (fun n => nonempty_Icc.mpr (by apply div_le_div_of_nonneg_right <;> first | positivity | linarith)) (fun _ => isCompact_Icc) (fun _ => isClosed_Icc)
  refine ⟨c, fun n => ?_⟩
  obtain ⟨a,b⟩ := mem_iInter.mp hc n
  rw [div_le_iff₀ (by positivity),pow_succ,k] at a
  rw [le_div_iff₀ (by positivity),pow_succ,k] at b
  push_cast at a b
  let t := c*8^n - (k n : ℝ)
  have e : sin (2*Real.pi*c*8^n) = sin (2*Real.pi*t) := by
    rw [← sin_add_int_mul_two_pi (2*Real.pi*t) (k n)]
    congr 1
    dsimp [t]; ring
  rw [e]; by_cases hp : n.Prime
  · simp [d,hp] at a b
    have h : 0 < t := by dsimp [t]; linarith
    have j : t < 1/2 := by dsimp [t]; linarith
    exact iff_of_true (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_pos (sub_pos.mpr j) pi_pos])).le hp
  · simp [d,hp] at a b
    have h : t < 0 := by dsimp [t]; linarith
    have j : -1/2 < t := by dsimp [t]; linarith
    have hh : 0 < sin (-(2*Real.pi*t)) := sin_pos_of_pos_of_lt_pi (by nlinarith [mul_neg_of_pos_of_neg pi_pos h]) (by nlinarith [mul_pos (sub_pos.mpr j) pi_pos])
    rw [sin_neg] at hh
    exact iff_of_false (by linarith) hp

theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  obtain ⟨c,hc⟩ := coding
  refine ⟨c, fun x => ?_⟩
  let s := sin (2*Real.pi*c*(8:ℝ)^x)
  change sin (Real.pi*x)^2 + (|x|-x) + (|s|-s) = 0 ↔ _
  constructor
  · intro h
    have a := le_abs_self x
    have b := le_abs_self s
    have eq : sin (Real.pi*x) = 0 := by nlinarith [sq_nonneg (sin (Real.pi*x))]
    obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp eq
    have ex : x = (z:ℝ) := by apply mul_left_cancel₀ pi_pos.ne'; linarith only [hz]
    have xx : 0 ≤ x := by linarith [abs_nonneg x, sq_nonneg (sin (Real.pi*x))]
    have zz : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by rwa [← ex])
    lift z to ℕ using zz
    refine ⟨z, (hc z).mp ?_, by simpa using ex⟩
    have ss : 0 ≤ s := by linarith [abs_nonneg s, sq_nonneg (sin (Real.pi*x))]
    simpa [s,ex,rpow_natCast] using ss
  · rintro ⟨p,hp,rfl⟩
    have e : sin (Real.pi*(p:ℝ)) = 0 := sin_eq_zero_iff.mpr ⟨p, by push_cast; ring⟩
    have hs : 0 ≤ s := by simpa [s,rpow_natCast] using (hc p).mpr hp
    rw [e,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)), abs_of_nonneg hs]; ring

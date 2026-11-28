import OMAStatements.S_oeis_a078489
import Mathlib

namespace LTS_A078489

open OMA.S_oeis_a078489

noncomputable def Q (n x : ℝ) : ℝ := x^2 + (n-1)*x - n*(n+1)

theorem choose_product (n j : ℕ) (hn : 0 < n) (hj : 2 ≤ j) :
    Nat.choose n j * (j*(j-1)) = Nat.choose (n-1) (j-2) * (n*(n+1-j)) := by
  have h1 := Nat.add_one_mul_choose_eq (n-1) (j-1)
  rw [show n-1+1=n by omega, show j-1+1=j by omega] at h1
  have h2 := Nat.choose_succ_right_eq (n-1) (j-2)
  rw [show j-2+1=j-1 by omega, show n-1-(j-2)=n+1-j by omega] at h2
  calc
    _ = (Nat.choose n j * j)*(j-1) := by ring
    _ = n * (Nat.choose (n-1) (j-1)*(j-1)) := by rw [← h1]; ring
    _ = _ := by rw [h2]; ring

theorem qualifies (n j : ℕ) (hn : 0 < n) (hj : 2 ≤ j) (hjn : j ≤ n+1) :
    Nat.choose n j ≤ Nat.choose (n-1) (j-2) ↔ 0 ≤ Q n j := by
  have hpositive := Nat.choose_pos (show j-2 ≤ n-1 by omega)
  have hf : 0 < j*(j-1) := Nat.mul_pos (by omega) (by omega)
  have cast_bound :
      (((n*(n+1-j) : ℕ) : ℝ) ≤ ((j*(j-1) : ℕ) : ℝ)) ↔ 0 ≤ Q n j := by
    push_cast [Nat.cast_sub hjn, Nat.cast_sub (by omega : 1 ≤ j)]
    unfold Q
    constructor <;> intro h <;> linarith
  calc
    _ ↔ Nat.choose n j * (j*(j-1)) ≤ Nat.choose (n-1) (j-2) * (j*(j-1)) :=
      (mul_le_mul_iff_of_pos_right hf).symm
    _ ↔ Nat.choose (n-1) (j-2) * (n*(n+1-j)) ≤ Nat.choose (n-1) (j-2) * (j*(j-1)) := by
      rw [choose_product n j hn hj]
    _ ↔ n*(n+1-j) ≤ j*(j-1) := mul_le_mul_iff_of_pos_left hpositive
    _ ↔ _ := by exact_mod_cast cast_bound

theorem q_mono (n x y : ℝ) (hn : 1 ≤ n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Q n x ≤ Q n y := by
  have h1 := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hxy)
  unfold Q
  nlinarith

theorem q_value (n α d : ℝ) (hα : α^2+α=1) :
    Q n (α*n+d) = n*((1+2*α)*d-(1+α))+d^2-d := by
  unfold Q
  linear_combination n^2*hα

theorem least (n j : ℕ) (hn : 0 < n) (hlo : 2 ≤ j) (hhi : j ≤ n+1)
    (hq : 0 ≤ Q n j) (hprev : Q n (j-1 : ℕ) < 0) : IsLeast (thresholdIndices n) j := by
  refine ⟨⟨hlo, hhi, (qualifies n j hn hlo hhi).mpr hq⟩, ?_⟩
  intro x hx
  change 2≤x ∧ x≤n+1 ∧ Nat.choose n x ≤ Nat.choose (n-1) (x-2) at hx
  change j ≤ x
  by_contra! h
  have hm : (x:ℝ) ≤ ((j-1:ℕ):ℝ) := by exact_mod_cast (show x ≤ j-1 by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hbad := (q_mono n x (j-1:ℕ) hn' (by positivity) hm).trans_lt hprev
  exact (not_lt_of_ge ((qualifies n x hn hx.1 hx.2.1).mp hx.2.2)) hbad

set_option maxHeartbeats 800000 in
theorem identity (n : ℕ) (hn : 0<n) :
    ∃ j : ℕ, IsLeast (thresholdIndices n) j ∧
      complementaryBeatty (j+n-1) = hofstadterG (upperBeatty n) := by
  let α : ℝ := (Real.sqrt 5-1)/2
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (5:ℝ)
  have hα0 : 0 < α := by dsimp [α]; nlinarith
  have hα1 : α < 1 := by dsimp [α]; nlinarith
  have hα : α^2+α=1 := by
    dsimp [α]
    linear_combination (1/4:ℝ)*hs
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  let r : ℕ := ⌊α*(n:ℝ)⌋₊
  let p : ℝ := α*n-r
  let g : ℝ := α+(2-α)*p
  let s : ℕ := n+2*r
  have hrle : (r:ℝ) ≤ α*n := Nat.floor_le (by positivity)
  have hrhi : α*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hr : (r:ℝ) = α*n-p := by dsimp [p]; ring
  have hrlt : r < n := by
    exact_mod_cast hrle.trans_lt (mul_lt_of_lt_one_left hnR hα1)
  have hbpos : 0 < 2-α := by linarith
  have hg0 : 0 ≤ g := by dsimp [g]; linarith [mul_nonneg hbpos.le hp0]
  have hg2 : g < 2 := by dsimp [g]; linarith [mul_lt_of_lt_one_right hbpos hp1]
  have hpα0 : 0 ≤ α*p := mul_nonneg hα0.le hp0
  have hpα1 : α*p < α := mul_lt_of_lt_one_right hα0 hp1
  have hu : upperBeatty n = 3*n+r := by
    unfold upperBeatty
    rw [show (5+Real.sqrt 5)/2 = 3+α by dsimp [α]; ring]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> nlinarith
  have hG : ((upperBeatty n:ℝ)+1)/((1+Real.sqrt 5)/2) = (s:ℝ)+g := by
    rw [hu, show (1+Real.sqrt 5)/2 = 1+α by dsimp [α]; ring]
    apply (div_eq_iff (by positivity : 1+α ≠ 0)).mpr
    dsimp [s,g]
    push_cast
    rw [hr]
    linear_combination (p-1-2*(n:ℝ))*hα
  have hb : (5-Real.sqrt 5)/2 = 2-α := by dsimp [α]; ring
  have hC : (((n+r:ℕ):ℝ)*((5-Real.sqrt 5)/2)) = (s:ℝ)+α*p := by
    dsimp [s]
    rw [hb]
    push_cast
    rw [hr]
    linear_combination -(n:ℝ)*hα
  have hC0 : complementaryBeatty (n+r) = s := by
    unfold complementaryBeatty
    rw [hC]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith
  have hC1 : complementaryBeatty (n+r+1) = s+1 := by
    unfold complementaryBeatty
    rw [show (((n+r+1:ℕ):ℝ)*((5-Real.sqrt 5)/2)) =
        (((n+r:ℕ):ℝ)*((5-Real.sqrt 5)/2))+(2-α) by push_cast; rw [hb]; ring, hC]
    apply (Nat.floor_eq_iff (by linarith [show 0 ≤ (s:ℝ) by positivity])).mpr
    push_cast
    constructor <;> linarith
  have hq0 : Q n r < 0 := by
    apply (q_mono n r (α*n) hn1 (by positivity) hrle).trans_lt
    have h := q_value (n:ℝ) α 0 hα
    norm_num at h
    rw [h]
    have hh : 0 < (n:ℝ)*(1+α) := by positivity
    linarith
  have hq1 : Q n ((r+1:ℕ):ℝ) = (n:ℝ)*(1+α)*(1-g)-p*(1-p) := by
    push_cast
    rw [show (r:ℝ)+1=α*n+(1-p) by rw [hr]; ring, q_value _ _ _ hα]
    dsimp [g]
    linear_combination (n:ℝ)*(1-p)*hα
  have hq2 : 0 ≤ Q n ((r+2:ℕ):ℝ) := by
    have hm : α*n+1 ≤ ((r+2:ℕ):ℝ) := by push_cast; rw [hr]; linarith
    have h := q_value (n:ℝ) α 1 hα
    have hbase : 0 ≤ Q n (α*n+1) := by
      rw [h]
      have hh : 0 ≤ (n:ℝ)*α := by positivity
      nlinarith
    exact hbase.trans (q_mono n (α*n+1) (r+2:ℕ) hn1 (by positivity) hm)
  by_cases hsmall : g < 1
  · have hleading : 0 ≤ (n:ℝ)*(1+α)*(1-g) := mul_nonneg (by positivity) (by linarith)
    have hloss : p*(1-p) < 1 := by nlinarith [sq_nonneg p]
    have hround : -1 < Q n ((r+1:ℕ):ℝ) := by rw [hq1]; linarith
    let z : ℤ := ((r+1:ℕ):ℤ)^2 + ((n:ℤ)-1)*((r+1:ℕ):ℤ) - (n:ℤ)*((n:ℤ)+1)
    have hz : (z:ℝ) = Q n ((r+1:ℕ):ℝ) := by dsimp [z,Q]; push_cast; ring
    have hz' : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℝ) < (z:ℝ) by rwa [hz])
    have hqual : 0 ≤ Q n ((r+1:ℕ):ℝ) := by
      rw [← hz]
      exact_mod_cast (show 0 ≤ z by omega)
    have hlo : 2 ≤ r+1 := by
      by_contra! h
      have he : r+1=1 := by omega
      rw [he] at hqual
      norm_num [Q] at hqual
      nlinarith [mul_pos hnR hnR]
    refine ⟨r+1, least n (r+1) hn hlo (by omega) hqual (by simpa using hq0), ?_⟩
    rw [show r+1+n-1=n+r by omega, hC0]
    unfold hofstadterG
    rw [hG]
    symm
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith
  · have hge : 1 ≤ g := le_of_not_gt hsmall
    have hp : 0 < p := by
      by_contra! h
      have : p = 0 := le_antisymm h hp0
      simp [g, this] at hge
      linarith
    have hleading : (n:ℝ)*(1+α)*(1-g) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hloss : 0 < p*(1-p) := mul_pos hp (by linarith)
    have hqbad : Q n ((r+1:ℕ):ℝ) < 0 := by rw [hq1]; linarith
    refine ⟨r+2, least n (r+2) hn (by omega) (by omega) hq2 (by simpa using hqbad), ?_⟩
    rw [show r+2+n-1=n+r+1 by omega, hC1]
    unfold hofstadterG
    rw [hG]
    symm
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> linarith

end LTS_A078489

open OMA.S_oeis_a078489 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078489.main := by
  exact LTS_A078489.identity

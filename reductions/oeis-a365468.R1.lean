import OMAStatements.S_oeis_a365468

/-!
# Four-defect square Hardinian arrays (OEIS A365468)

Dougherty-Bliss and Kauers, *Hardinian Arrays*, Electronic Journal of
Combinatorics 31(2), 2024, Section 3, https://doi.org/10.37236/12358 .
The proposed reduction separates their path enumeration, in positive
Cauchy--Binet form, from the confluent asymptotic for binomial minors.
Four ordered row deficits are parametrized by four unrestricted gaps.
The geometric Vandermonde normalization and summation of the local
asymptotics are proved below.
-/


namespace Hardinian
open Filter Topology BigOperators Polynomial

theorem poly_geom (P : ℝ[X]) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => P.eval (n : ℝ) * q^n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq' => simpa only [Polynomial.eval_add, add_mul] using hp.add hq'
  | monomial k a =>
    simpa only [Polynomial.eval_monomial, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left a

private theorem telescoped (P : ℝ[X]) {f : ℕ → ℝ} {q : ℝ} (hq : ‖q‖ < 1)
    (he : ∀ n : ℕ, f n = P.eval (n:ℝ) - q * P.eval ((n:ℝ)+1)) :
    HasSum (fun n : ℕ => f n * q^n) (P.eval 0) := by
  let g : ℕ → ℝ := fun n => P.eval (n:ℝ) * q^n
  have h : Summable g := poly_geom P hq
  have h' := (summable_nat_add_iff 1).2 h
  have hv : (∑' n, g n) - (∑' n, g (n+1)) = P.eval 0 := by
    rw [h.tsum_eq_zero_add]
    simp [g]
  rw [← hv]
  apply (h.hasSum.sub h'.hasSum).congr_fun
  intro n
  simp only [he, g, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem join {α β : Type} {f : α × β → ℝ} {g : α → ℝ} {v : ℝ}
    (hf : 0 ≤ f) (hx : ∀ a, HasSum (fun b => f (a,b)) (g a)) (hg : HasSum g v) :
    HasSum f v := by
  have he : ∀ a, ∑' b, f (a,b) = g a := fun a => (hx a).tsum_eq
  have hs : Summable f := (summable_prod_of_nonneg hf).2
    ⟨fun a => (hx a).summable, by simpa only [he] using hg.summable⟩
  rw [← hg.tsum_eq, ← funext he, ← hs.tsum_prod]
  exact hs.hasSum


private abbrev Gaps := ℕ × ℕ × ℕ × ℕ

/-- Vandermonde of the four ordered deficits x, x+y+1, x+y+z+2, x+y+z+w+3. -/
private def deltaG (y z w : ℝ) : ℝ :=
  (y+1)*(z+1)*(w+1)*(y+z+2)*(z+w+2)*(y+z+w+3)

private noncomputable def gapWeight (g : Gaps) : ℝ :=
  (1/4:ℝ)^6 * (1/256:ℝ)^g.1 * (1/64:ℝ)^g.2.1 *
    (1/16:ℝ)^g.2.2.1 * (1/4:ℝ)^g.2.2.2

private noncomputable def gapDelta (g : Gaps) : ℝ := deltaG g.2.1 g.2.2.1 g.2.2.2

private noncomputable def cert1 (y z : ℝ) : ℝ[X] :=
  C ((4 / 3) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2)) * X^6 + C ((8 / 3) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * (y + (2 * z) + 7)) * X^5 + C ((4 / 9) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((3 * (y ^ 2)) + (18 * y * z) + (64 * y) + (18 * (z ^ 2)) + (134 * z) + 259)) * X^4 + C ((8 / 27) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * z) + (33 * (y ^ 2)) + (27 * y * (z ^ 2)) + (216 * y * z) + (437 * y) + (18 * (z ^ 3)) + (225 * (z ^ 2)) + (949 * z) + 1406)) * X^3 + C ((4 / 27) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * (z ^ 2)) + (90 * (y ^ 2) * z) + (201 * (y ^ 2)) + (18 * y * (z ^ 3)) + (288 * y * (z ^ 2)) + (1386 * y * z) + (2236 * y) + (9 * (z ^ 4)) + (198 * (z ^ 3)) + (1485 * (z ^ 2)) + (4964 * z) + 6568)) * X^2 + C ((32 / 81) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * (z ^ 2)) + (63 * (y ^ 2) * z) + (120 * (y ^ 2)) + (18 * y * (z ^ 3)) + (207 * y * (z ^ 2)) + (846 * y * z) + (1264 * y) + (9 * (z ^ 4)) + (144 * (z ^ 3)) + (918 * (z ^ 2)) + (2831 * z) + 3616)) * X^1 + C ((16 / 243) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((45 * (y ^ 2) * (z ^ 2)) + (288 * (y ^ 2) * z) + (528 * (y ^ 2)) + (90 * y * (z ^ 3)) + (954 * y * (z ^ 2)) + (3744 * y * z) + (5504 * y) + (45 * (z ^ 4)) + (666 * (z ^ 3)) + (4077 * (z ^ 2)) + (12352 * z) + 15680)) * X^0

private noncomputable def stage1 (y z : ℝ) : ℝ :=
  ((16 / 243) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((45 * (y ^ 2) * (z ^ 2)) + (288 * (y ^ 2) * z) + (528 * (y ^ 2)) + (90 * y * (z ^ 3)) + (954 * y * (z ^ 2)) + (3744 * y * z) + (5504 * y) + (45 * (z ^ 4)) + (666 * (z ^ 3)) + (4077 * (z ^ 2)) + (12352 * z) + 15680))

private theorem sum1 (y z : ℝ) :
    HasSum (fun w : ℕ => ((deltaG y z w)^2) * (1/4:ℝ)^w) (stage1 y z) := by
  have h := telescoped (cert1 y z) (f := fun w : ℕ => (deltaG y z w)^2) (q := 1/4)
    (by norm_num) (by
      intro w
      simp [cert1, deltaG]
      ring)
  convert h using 1
  simp [cert1, stage1]

private noncomputable def cert2 (y : ℝ) : ℝ[X] :=
  C ((256 / 81) * ((y + 1) ^ 2)) * X^8 + C ((1024 / 243) * ((y + 1) ^ 2) * ((3 * y) + 16)) * X^7 + C ((512 / 729) * ((y + 1) ^ 2) * ((27 * (y ^ 2)) + (327 * y) + 919)) * X^6 + C ((512 / 729) * ((y + 1) ^ 2) * ((18 * (y ^ 3)) + (405 * (y ^ 2)) + (2613 * y) + 5120)) * X^5 + C ((256 / 2187) * ((y + 1) ^ 2) * ((27 * (y ^ 4)) + (1278 * (y ^ 3)) + (15561 * (y ^ 2)) + (70806 * y) + 107803)) * X^4 + C ((512 / 6561) * ((y + 1) ^ 2) * ((351 * (y ^ 4)) + (9216 * (y ^ 3)) + (80514 * (y ^ 2)) + (288705 * y) + 362656)) * X^3 + C ((256 / 6561) * ((y + 1) ^ 2) * ((2241 * (y ^ 4)) + (43650 * (y ^ 3)) + (308673 * (y ^ 2)) + (932160 * y) + 1018048)) * X^2 + C ((16384 / 19683) * ((y + 1) ^ 2) * ((135 * (y ^ 4)) + (2286 * (y ^ 3)) + (14373 * (y ^ 2)) + (38982 * y) + 39040)) * X^1 + C ((16384 / 59049) * ((y + 1) ^ 2) * ((189 * (y ^ 4)) + (3006 * (y ^ 3)) + (17865 * (y ^ 2)) + (45888 * y) + 44096)) * X^0

private noncomputable def stage2 (y : ℝ) : ℝ :=
  ((16384 / 59049) * ((y + 1) ^ 2) * ((189 * (y ^ 4)) + (3006 * (y ^ 3)) + (17865 * (y ^ 2)) + (45888 * y) + 44096))

private theorem sum2 (y : ℝ) :
    HasSum (fun z : ℕ => (stage1 y z) * (1/16:ℝ)^z) (stage2 y) := by
  have h := telescoped (cert2 y) (f := fun z : ℕ => stage1 y z) (q := 1/16)
    (by norm_num) (by
      intro z
      simp [cert2, stage1]
      ring)
  convert h using 1
  simp [cert2, stage2]

private noncomputable def cert3  : ℝ[X] :=
  C (1048576 / 19683) * X^6 + C (2097152 / 2187) * X^5 + C (45088768 / 6561) * X^4 + C (4332716032 / 177147) * X^3 + C (2675965952 / 59049) * X^2 + C (268435456 / 6561) * X^1 + C (22817013760 / 1594323) * X^0

private noncomputable def stage3  : ℝ :=
  (22817013760 / 1594323)

private theorem sum3  :
    HasSum (fun y : ℕ => (stage2 y) * (1/64:ℝ)^y) (stage3 ) := by
  have h := telescoped (cert3 ) (f := fun y : ℕ => stage2 y) (q := 1/64)
    (by norm_num) (by
      intro y
      simp [cert3, stage2]
      ring)
  convert h using 1
  simp [cert3, stage3]

theorem geometric_normalization :
    HasSum (fun g : Gaps => gapWeight g * gapDelta g ^ 2)
      (144 * 4^10 / 3^16 : ℝ) := by
  let F (y z w : ℕ) : ℝ := deltaG y z w ^ 2 * (1/4:ℝ)^w
  let G (y : ℕ) (zw : ℕ × ℕ) : ℝ := F y zw.1 zw.2 * (1/16:ℝ)^zw.1
  let H (g : ℕ × ℕ × ℕ) : ℝ := G g.1 g.2 * (1/64:ℝ)^g.1
  have sz (y : ℕ) : HasSum (G y) (stage2 y) := by
    apply join (g := fun z : ℕ => stage1 y z * (1/16:ℝ)^z) _ _ (sum2 y)
    · intro a
      dsimp [G,F]
      positivity
    · intro z
      exact (sum1 y z).mul_right _
  have sy : HasSum H stage3 := by
    apply join (g := fun y : ℕ => stage2 y * (1/64:ℝ)^y) _ _ sum3
    · intro a
      dsimp [H,G,F]
      positivity
    · intro y
      exact (sz y).mul_right _
  have sx := hasSum_geometric_of_lt_one (r := (1/256:ℝ)) (by norm_num) (by norm_num)
  have st := sx.mul_left ((1/4:ℝ)^6 * stage3)
  have hex : HasSum (fun g : Gaps => H g.2 * ((1/4:ℝ)^6*(1/256:ℝ)^g.1))
      (((1/4:ℝ)^6 * stage3) * (1-1/256)⁻¹) := by
    apply join (g := fun x : ℕ => ((1/4:ℝ)^6 * stage3) * (1/256:ℝ)^x) _ _ st
    · intro g
      dsimp [H,G,F]
      positivity
    · intro x
      rw [show ((1/4:ℝ)^6 * stage3) * (1/256:ℝ)^x = stage3 * ((1/4:ℝ)^6*(1/256:ℝ)^x) by ring]
      exact sy.mul_right _
  convert hex using 1
  · ext g
    dsimp [gapWeight,gapDelta,H,G,F]
    ring
  · norm_num [stage3]

end Hardinian


namespace Hardinian
open Filter Topology BigOperators

private def deficits (g : Gaps) : Fin 4 → ℕ :=
  ![g.1+g.2.1+g.2.2.1+g.2.2.2+3, g.1+g.2.1+g.2.2.1+2, g.1+g.2.1+1, g.1]

private noncomputable def binomialMass (k i : ℕ) : ℝ := (k.choose i : ℝ) / 2^k

private noncomputable def minorMass (N : ℕ) (g : Gaps) : ℝ := by
  classical
  exact if deficits g 0 ≤ N then
    ∑ i ∈ (Finset.univ : Finset (Fin 4 → Fin (N+1))).filter StrictMono,
      Matrix.det (fun a b : Fin 4 => binomialMass (N-deficits g a) (i b).val)
    else 0

end Hardinian

namespace Hardinian
open Filter Topology BigOperators

private noncomputable def height (g : Gaps) : ℝ :=
  ((g.1:ℝ)+1)^16 * ((g.2.1:ℝ)+1)^16 * ((g.2.2.1:ℝ)+1)^16 * ((g.2.2.2:ℝ)+1)^16

private theorem sum_bound (C : ℝ) :
    Summable fun g : Gaps => gapWeight g * (C * height g)^2 := by
  let F (q : ℝ) (j : ℕ) := ((j:ℝ)+1)^32 * q^j
  have hf {q : ℝ} (hq : ‖q‖ < 1) : Summable (F q) := by
    apply (poly_geom ((Polynomial.X + 1)^32) hq).congr
    intro n
    dsimp only [F]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have nn {q : ℝ} (h : 0 ≤ q) : 0 ≤ F q := by intro i; dsimp [F]; positivity
  have s := (hf (q := 1/256) (by norm_num)).mul_of_nonneg
    ((hf (q := 1/64) (by norm_num)).mul_of_nonneg
      ((hf (q := 1/16) (by norm_num)).mul_of_nonneg (hf (q := 1/4) (by norm_num))
        (nn (by norm_num)) (nn (by norm_num)))
      (nn (by norm_num)) (fun u => mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)))
    (nn (by norm_num)) (fun u => mul_nonneg (nn (by norm_num) _)
      (mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)))
  apply (s.mul_left ((1/4:ℝ)^6*C^2)).congr
  intro g
  dsimp only [F, height, gapWeight]
  simp only [mul_pow, ← pow_mul, show 16 * 2 = 32 by decide]
  generalize (g.1:ℝ) + 1 = a
  generalize (g.2.1:ℝ) + 1 = b
  generalize (g.2.2.1:ℝ) + 1 = c
  generalize (g.2.2.2:ℝ) + 1 = d
  ring

end Hardinian

namespace OMA.R_oeis_a365468_R1
open Hardinian Filter Topology

/-- Path enumeration of the source in terms of sums of Pascal minors. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
    (OMA.S_oeis_a365468.a n : ℝ) = (256:ℝ)^n / 4^8 *
      ∑' g : Gaps, gapWeight g * minorMass (n-2) g ^ 2

/-- The local binomial-minor limit and a uniform degree bound for ordered row deficits. -/
def H2 : Prop :=
  (∀ g : Gaps, Tendsto (fun n : ℕ => (n:ℝ)^3 * minorMass (n-2) g) atTop
    (𝓝 (gapDelta g / (24*Real.pi)))) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ∀ g : Gaps,
    |(n:ℝ)^3 * minorMass (n-2) g| ≤ C*height g)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365468.main := by
  intro h₁ h₂
  rcases h₂ with ⟨point, C, hc, env⟩
  let f (n : ℕ) (g : Gaps) := gapWeight g * ((n:ℝ)^3 * minorMass (n-2) g)^2
  have hd := tendsto_tsum_of_dominated_convergence (f := f) (Hardinian.sum_bound C)
    (fun g => tendsto_const_nhds.mul ((point g).pow 2)) (by
      filter_upwards [eventually_ge_atTop 6] with n hn
      intro g
      have hw : 0 ≤ gapWeight g := by dsimp [gapWeight]; positivity
      have ne := env n hn g
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ne)).mpr ne
        |> (by simpa only [sq_abs] using ·)) hw)
  have normalize : (∑' g : Gaps, gapWeight g * (gapDelta g / (24*Real.pi))^2) =
      (144 * 4^10 / 3^16 : ℝ) / (24*Real.pi)^2 := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [tsum_div_const, geometric_normalization.tsum_eq]
  rw [normalize] at hd
  let L : ℝ := (144 * 4^10 / 3^16 : ℝ) / (24*Real.pi)^2
  have hL : L ≠ 0 := by dsimp [L]; positivity
  change Tendsto (fun n => ∑' g, f n g) atTop (𝓝 L) at hd
  have hquot : Tendsto (fun n => (∑' g, f n g) / L) atTop (𝓝 1) := by
    simpa only [div_self hL] using (hd.div_const L)
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 6] with n hn
  change (∑' g, f n g) / L = (OMA.S_oeis_a365468.a n : ℝ) /
    ((2^2 / (3^16 * Real.pi^2)) * (256:ℝ)^n / (n:ℝ)^6)
  have hr : ∀ g, f n g = (n:ℝ)^6 * (gapWeight g * minorMass (n-2) g^2) := by
    intro g; dsimp [f]; ring
  simp_rw [hr]
  rw [tsum_mul_left, h₁ n hn]
  have hpos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [L]
  field_simp [Real.pi_ne_zero,hpos]
  ring

end OMA.R_oeis_a365468_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3
import Mathlib

/-! Transport to an exact maximizer with nearly optimal cells. The interval
extremizer and positive-step characterization follow the accepted lower.R3
reduction by mucoucah. Behrend's quantitative bound is from Mathlib.
The mixed digit product, bounded window, and cell deficit are as in the
companion research note FlatExtremizers by npnelson. -/
namespace Erdos142.GridTransportProof
open Finset Filter Real

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hs hf

private lemma r_mono {k : ℕ} (_ : 1 < k) : Monotone (r k) :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone k

private lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  obtain ⟨S,s,f,e⟩ := exists_maximizer hk N
  exact ⟨S,s,f,e.symm⟩

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le k (q * N) N).trans (Nat.add_le_add_right ih _)

private lemma midpoint {B : Finset ℕ} (hf : (B : Set ℕ).IsAPOfLengthFree 3)
    {i j k : ℕ} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (h : i+k = j+j) : i = j := by
  have no := (apFree_iff (by decide : 1 < 3)).mp hf
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply no ⟨i, j-i, by omega, ?_⟩
    intro t ht
    interval_cases t <;> try simp only [zero_mul, one_mul, add_zero]
    · exact hi
    · simpa [show i+(j-i) = j by omega] using hj
    · simpa [show i+2*(j-i) = k by omega] using hk
  · apply no ⟨k, j-k, by omega, ?_⟩
    intro t ht
    interval_cases t <;> try simp only [zero_mul, one_mul, add_zero]
    · exact hk
    · simpa [show k+(j-k) = j by omega] using hj
    · simpa [show k+2*(j-k) = i by omega] using hi

theorem palette_lower (m : ℕ) :
    (m:ℝ)*Real.exp (-4*Real.sqrt (Real.log m)) ≤ (r 3 m : ℝ) := by
  obtain ⟨B,hB,hsize,hfree⟩ := rothNumberNat_spec m
  let U := B.image Nat.succ
  have hU : U ⊆ Icc 1 m := by
    rintro _ hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hB hb)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have no : (U : Set ℕ).IsAPOfLengthFree 3 := by
    apply (apFree_iff (by decide : 1 < 3)).mpr
    rintro ⟨x,d,hd,h⟩
    obtain ⟨i,hi,hx⟩ := mem_image.mp (by simpa using h 0 (by decide) : x ∈ U)
    obtain ⟨j,hj,hy⟩ := mem_image.mp (by simpa using h 1 (by decide) : x+d ∈ U)
    obtain ⟨k,hk,hz⟩ := mem_image.mp (h 2 (by decide))
    have := hfree hi hj hk (by omega)
    omega
  have bound := card_le_r hU no
  rw [show U.card = rothNumberNat m by simpa [U,card_image_of_injective _ Nat.succ_injective] using hsize] at bound
  exact (Behrend.roth_lower_bound (N := m)).trans (by exact_mod_cast bound)

theorem mixed_palette_product {k t m ℓ : ℕ} (length : 3 ≤ ℓ) (hk : 0 < k)
    (space : 2*k*t ≤ m) : r 3 k * r ℓ t ≤ r ℓ m := by
  classical
  obtain ⟨B,hB,hb,bs⟩ := extremizer (by decide : 1 < 3) k
  obtain ⟨T,hT,ht,ts⟩ := extremizer (show 1 < ℓ by omega) t
  let code (p : ℕ × ℕ) := p.1 + 2*k*(p.2-1)
  let U := (B ×ˢ T).image code
  have bounds {p : ℕ × ℕ} (hp : p ∈ B ×ˢ T) :
      p.1 ∈ Icc 1 k ∧ p.2 ∈ Icc 1 t := ⟨hB (mem_product.mp hp).1,hT (mem_product.mp hp).2⟩
  have remn {p : ℕ × ℕ} (hp : p ∈ B ×ˢ T) : code p % (2*k) = p.1 := by
    have := (mem_Icc.mp (bounds hp).1).2
    simp [code,Nat.mod_eq_of_lt (by omega : p.1 < 2*k)]
  have inj : Set.InjOn code (B ×ˢ T : Finset _) := by
    intro p hp q hq he
    have low := (remn hp).symm.trans ((congrArg (· % (2*k)) he).trans (remn hq))
    have hi := (mem_Icc.mp (bounds hp).2).1
    have hj := (mem_Icc.mp (bounds hq).2).1
    have same : 2*k*(p.2-1) = 2*k*(q.2-1) := by simp_all only [code,Nat.add_right_inj]
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*k) same
    exact Prod.ext low (by omega)
  have inRange : U ⊆ Icc 1 m := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨i₁,i₂⟩ := mem_Icc.mp (bounds hp).1
    obtain ⟨j₁,j₂⟩ := mem_Icc.mp (bounds hp).2
    have step : 2*k*(p.2-1) + 2*k = 2*k*p.2 := by
      rw [← Nat.mul_succ, show (p.2-1).succ = p.2 by omega]
    have := Nat.mul_le_mul_left (2*k) j₂
    exact mem_Icc.mpr ⟨by dsimp [code]; omega,by dsimp [code]; omega⟩
  have quo {p : ℕ × ℕ} (hp : p ∈ B ×ˢ T) : code p / (2*k) = p.2-1 := by
    have := (mem_Icc.mp (bounds hp).1).2
    simp [code,Nat.add_mul_div_left _ _ (by omega : 0<2*k),Nat.div_eq_of_lt (by omega : p.1<2*k)]
  have free : (U : Set ℕ).IsAPOfLengthFree ℓ := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨x,d,hd,h⟩
    obtain ⟨p,hp,hx⟩ := mem_image.mp (by simpa using h 0 (by omega) : x ∈ U)
    obtain ⟨q,hq,hy⟩ := mem_image.mp (by simpa using h 1 (by omega) : x+d ∈ U)
    obtain ⟨s,hs,hz⟩ := mem_image.mp (h 2 (by omega))
    have mid : code p + code s = code q + code q := by omega
    have castMid : (p.1:ℤ) + (2*k:ℤ)*(p.2-1:ℕ) + ((s.1:ℤ)+(2*k:ℤ)*(s.2-1:ℕ)) =
        (q.1:ℤ)+(2*k:ℤ)*(q.2-1:ℕ) + ((q.1:ℤ)+(2*k:ℤ)*(q.2-1:ℕ)) := by
      dsimp [code] at mid
      exact_mod_cast mid
    have dvd : (2*(k:ℤ)) ∣ (p.1:ℤ) + s.1 - 2*q.1 :=
      ⟨2*((q.2-1:ℕ):ℤ) - (p.2-1:ℕ) - (s.2-1:ℕ),by linarith only [castMid]⟩
    have ip := mem_Icc.mp (bounds hp).1
    have iq := mem_Icc.mp (bounds hq).1
    have ir := mem_Icc.mp (bounds hs).1
    have low := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.mpr ⟨by omega,by omega⟩)
    have low' := midpoint hb (mem_product.mp hp).1 (mem_product.mp hq).1
      (mem_product.mp hs).1 (by omega)
    have diff : (2*k)*(q.2-1) = (2*k)*(p.2-1)+d := by
      dsimp only [code] at hx hy
      omega
    have divs : (2*k:ℕ) ∣ d := by
      have both : (2*k) ∣ (2*k)*(p.2-1)+d := diff ▸ dvd_mul_right _ _
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp both
    obtain ⟨step,rfl⟩ := divs
    have pos : 0 < step := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hd
    apply (apFree_iff (by omega : 1<ℓ)).mp ht ⟨p.2,step,pos,?_⟩
    intro i hi
    obtain ⟨v,hv,eq⟩ := mem_image.mp (h i hi)
    rw [←hx,Nat.mul_left_comm i (2*k) step] at eq
    have high := congrArg (· / (2*k)) eq
    change code v / (2*k) = (code p + (2*k)*(i*step)) / (2*k) at high
    rw [quo hv,Nat.add_mul_div_left _ _ (by omega),quo hp] at high
    have := (mem_Icc.mp (bounds hp).2).1
    have := (mem_Icc.mp (bounds hv).2).1
    change p.2+i*step ∈ T
    rw [show p.2+i*step = v.2 by omega]
    exact (mem_product.mp hv).2
  simpa [U,card_image_of_injOn inj,bs,ts] using card_le_r inRange free

noncomputable def loss (k N : ℕ) : ℝ := Real.log ((N:ℝ) / r k N)

def Flat (q : ℕ) (ε : ℝ) (M : ℕ) : Prop :=
  loss 3 (q*M) ≤ loss 3 M + ε ∧ loss 4 (q*M) ≤ loss 4 M + ε

private lemma rpos {k N : ℕ} (hk : 1 < k) (hn : 0 < N) : 0 < r k N := by
  have sub : ({1} : Finset ℕ) ⊆ Icc 1 N := by simpa using (show 1 ≤ N by omega)
  have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨x,d,hd,step⟩
    have e0 := step 0 (by omega)
    have e1 := step 1 hk
    simp at e0 e1
    omega
  exact le_trans (by simp) (card_le_r sub free)

private lemma loss_log {k N : ℕ} (hk : 1 < k) (hn : 0 < N) :
    loss k N = Real.log N - Real.log (r k N) := by
  rw [loss,Real.log_div (by positivity) (by exact_mod_cast (rpos hk hn).ne')]

private lemma mult_lower {k q M : ℕ} (hk : 1 < k) (hq : 0 < q) (hm : 0 < M) :
    loss k M ≤ loss k (q*M) := by
  have rk : (0:ℝ) < r k M := by exact_mod_cast rpos hk hm
  have rn : (0:ℝ) < r k (q*M) := by exact_mod_cast rpos hk (Nat.mul_pos hq hm)
  have cmp : (r k (q*M):ℝ) ≤ q * r k M := by exact_mod_cast r_mul_le hk M q
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ rk rn,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ M by positivity)]

lemma behrend_loss {N : ℕ} (hn : 0 < N) : loss 3 N ≤ 4*Real.sqrt (Real.log N) := by
  have b := palette_lower N
  have pos : (0:ℝ) < r 3 N := by exact_mod_cast rpos (by decide) hn
  rw [loss,Real.log_le_iff_le_exp (by positivity),div_le_iff₀ pos]
  rw [show -4*Real.sqrt (Real.log N) = -(4*Real.sqrt (Real.log N)) by ring,Real.exp_neg] at b
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at b
  linarith

theorem palette_transfer {k q M : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hm : 0 < M) (b : ℕ) :
    loss k (q^(b+1)*M) ≤ loss k M + Real.log q + 4*Real.sqrt (b*Real.log q) := by
  have qp : 0 < q := by omega
  have k2 : 1 < k := by omega
  have B := mixed_palette_product (k := q^b) (t := M) (m := q^(b+1)*M)
    hk (pow_pos qp b) (by
    rw [pow_succ]
    simpa only [Nat.mul_comm (q^b) q] using Nat.mul_le_mul_right M (Nat.mul_le_mul_right (q^b) hq))
  have logB := Real.log_le_log (show (0:ℝ) < (r 3 (q^b):ℝ)*r k M by
    have := rpos k2 hm
    have := rpos (by decide : 1 < 3) (pow_pos qp b)
    positivity) (show (r 3 (q^b):ℝ)*r k M ≤ r k (q^(b+1)*M) by exact_mod_cast B)
  rw [Real.log_mul (by exact_mod_cast (rpos (by decide : 1 < 3) (pow_pos qp b)).ne')
    (by exact_mod_cast (rpos k2 hm).ne')] at logB
  have lower := behrend_loss (pow_pos qp b)
  rw [loss_log (by decide) (pow_pos qp b),Nat.cast_pow,Real.log_pow] at lower
  rw [loss_log k2 (Nat.mul_pos (pow_pos qp _) hm),loss_log k2 hm,
    Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith

lemma long_enough {θ ε Q : ℝ} (ht : 0 ≤ θ) (he : 0 < ε) (hQ : 0 ≤ Q) :
    ∃ b : ℕ, (1+θ)*(Q+4*Real.sqrt ((b:ℝ)*Q)) < (b+1)*ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+θ)*(Q+4*Real.sqrt Q+1)/ε+1)
  have np : (1:ℝ) ≤ n := by
    have : 0 ≤ (1+θ)*(Q+4*Real.sqrt Q+1)/ε := by positivity
    linarith
  have large : (1+θ)*(Q+4*Real.sqrt Q+1) < (n:ℝ)*ε := by
    apply (div_lt_iff₀ he).mp; linarith
  refine ⟨n^2,?_⟩
  rw [Nat.cast_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right large (show (0:ℝ)<n by linarith),
    mul_nonneg (show 0 ≤ (1+θ)*Q by positivity) (sub_nonneg.mpr np),
    mul_nonneg (show 0 ≤ 1+θ by linarith) (show (0:ℝ) ≤ n by positivity),he]

private lemma accumulation {s u : ℕ → ℝ} (sm : Monotone s) (um : Monotone u) (a b : ℕ)
    {ε : ℝ} (bad : ∀ j, a ≤ j → j < a+b →
      ¬ (s (j+1) ≤ s j + ε ∧ u (j+1) ≤ u j + ε)) :
    s a + u a + b*ε ≤ s (a+b) + u (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have prev := ih (fun j lo hi => bad j lo (by omega))
    have last := bad (a+b) (by omega) (by omega)
    have l₁ := sm (Nat.le_succ (a+b))
    have l₂ := um (Nat.le_succ (a+b))
    push Not at last
    push_cast
    rw [← Nat.add_assoc]
    by_cases e : s (a+b+1) ≤ s (a+b)+ε
    · have := last e
      linarith
    · push Not at e
      linarith

private lemma geom_monotone {q k N : ℕ} (hq : 0 < q) (hk : 1 < k) (hn : 0<N) :
    Monotone (fun j : ℕ => loss k (q^j*N)) := by
  apply monotone_nat_of_le_succ
  intro j
  simpa only [pow_succ',Nat.mul_assoc] using mult_lower hk hq (Nat.mul_pos (pow_pos hq j) hn)

theorem flat_window_at {q N b : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 0 < N)
    (budget : 2*(Real.log q+4*Real.sqrt ((b:ℝ)*Real.log q)) < ((b:ℝ)+1)*ε) :
    ∃ j ≤ b, Flat q ε (q^j*N) := by
  have qp : 0 < q := by omega
  by_contra! bad
  have total := accumulation (geom_monotone qp (by decide : 1<3) hn)
    (geom_monotone qp (by decide : 1<4) hn) 0 (b+1) (ε := ε)
    (fun j _ hj => by
      simpa only [Flat,pow_succ',Nat.mul_assoc] using bad j (by omega))
  simp only [Nat.zero_add,pow_zero,one_mul,Nat.cast_add,Nat.cast_one] at total
  linarith only [total,budget,palette_transfer (by decide : 3≤3) hq hn b,
    palette_transfer (by decide : 3≤4) hq hn b]

theorem flat_mass {k q m : ℕ} {ε : ℝ} (hk : 1 < k) (hq : 0 < q) (hm : 0 < m)
    (flat : loss k (q*m) ≤ loss k m + ε) : (1-ε)*q*r k m ≤ (r k (q*m) : ℝ) := by
  have exp_loss (n : ℕ) (hn : 0 < n) : Real.exp (-(loss k n)) = (r k n:ℝ)/n := by
    rw [loss,Real.exp_neg,Real.exp_log (by
      have h := rpos hk hn; positivity)]
    simp
  have cmp := Real.exp_le_exp.mpr (show -ε + -loss k m ≤ -loss k (q*m) by linarith)
  rw [Real.exp_add,exp_loss m hm,exp_loss (q*m) (Nat.mul_pos hq hm),Nat.cast_mul] at cmp
  have expbd := Real.add_one_le_exp (-ε)
  have low : (1-ε)*((r k m:ℝ)/m) ≤ (r k (q*m):ℝ)/(q*m) :=
    (mul_le_mul_of_nonneg_right (by linarith only [expbd] : 1-ε ≤ Real.exp (-ε)) (by positivity)).trans cmp
  field_simp at low
  nlinarith only [low]

def hits (A : Finset ℕ) (a d n : ℕ) : ℕ := ∑ j ∈ range n, if a+j*d ∈ A then 1 else 0

private lemma hits_add (A : Finset ℕ) (a d u v : ℕ) :
    hits A a d (u+v) = hits A a d u + hits A (a+u*d) d v := by
  simp only [hits,sum_range_add,Nat.add_mul,Nat.add_assoc]

private lemma hits_partition (A : Finset ℕ) (a d n : ℕ) :
    (∑ i ∈ range d, hits A (a+i) d n) = hits A a 1 (n*d) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [Nat.succ_mul,hits_add]
    calc
      _ = (∑ i ∈ range d, hits A (a+i) d n) + ∑ i ∈ range d,
          (if a+i+n*d ∈ A then 1 else 0) := by simp only [hits,sum_range_succ,sum_add_distrib]
      _ = _ := by rw [ih]; simp [hits,Nat.add_right_comm]

private lemma full_hits {A : Finset ℕ} {N : ℕ} (inside : A ⊆ Icc 1 N) :
    hits A 1 1 N = A.card := by
  let U := (range N).filter (fun x => 1+x ∈ A)
  have mapped : U.image Nat.succ = A := by
    ext z
    constructor
    · rintro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simpa [Nat.add_comm] using (mem_filter.mp hx).2
    · intro hz
      have zbd := mem_Icc.mp (inside hz)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [Nat.add_comm] using hz⟩,rfl⟩
  have hcard := congrArg Finset.card mapped
  simpa only [hits,U,mul_one,card_image_of_injective _ Nat.succ_injective,card_filter] using hcard

theorem hits_le {A : Finset ℕ} {k a d n : ℕ} (hk : 1 < k) (hd : 0 < d)
    (free : (A : Set ℕ).IsAPOfLengthFree k) : hits A a d n ≤ r k n := by
  let U := (range n).filter (fun j => a+j*d ∈ A)
  let B := U.image Nat.succ
  have sub : B ⊆ Icc 1 n := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have bd := mem_range.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have bf : (B : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨x,t,ht,ap⟩
    have hx : 1 ≤ x := (mem_Icc.mp (sub (by simpa using ap 0 (by omega)))).1
    apply (apFree_iff hk).mp free ⟨a+(x-1)*d,t*d,Nat.mul_pos ht hd,?_⟩
    intro i hi
    obtain ⟨y,hy,eq⟩ := mem_image.mp (ap i hi)
    have ey : y = x-1+i*t := by omega
    have mem := (mem_filter.mp hy).2
    change a+y*d ∈ A at mem
    change _ ∈ A
    convert mem using 1
    rw [ey]; ring
  simpa only [hits,B,U,card_image_of_injective _ Nat.succ_injective,card_filter] using card_le_r sub bf

theorem grid_deficit {A : Finset ℕ} {k Q M : ℕ} (hk : 1 < k) (hQ : 0 < Q)
    (inside : A ⊆ Icc 1 (Q*Q*M)) (free : (A : Set ℕ).IsAPOfLengthFree k)
    {i j : ℕ} (hi : i < Q) (hj : j < Q) :
    A.card + r k M ≤ hits A (1+i*(Q*M)+j) Q M + (Q*Q)*r k M := by
  let f (u v : ℕ) := hits A (1+u*(Q*M)+v) Q M
  have row (i : ℕ) : ∑ j ∈ range Q, f i j = hits A (1+i*(Q*M)) 1 (Q*M) := by
    simpa only [f,Nat.mul_comm M Q] using hits_partition A (1+i*(Q*M)) Q M
  have rows (s : ℕ) : (∑ i ∈ range s, ∑ j ∈ range Q, f i j) = hits A 1 1 (s*(Q*M)) := by
    induction s with
    | zero => simp [hits]
    | succ s ih => rw [sum_range_succ,ih,row,Nat.succ_mul,hits_add,Nat.mul_one]
  have total : (∑ i ∈ range Q, ∑ j ∈ range Q, f i j) = A.card := by
    rw [rows,← Nat.mul_assoc]
    exact full_hits inside
  have cap (u v : ℕ) : f u v ≤ r k M := hits_le hk hQ free
  have bound (u : ℕ) : (∑ v ∈ range Q, f u v) ≤ Q*r k M := by
    simpa using sum_le_sum (s:=range Q) (fun v _ => cap u v)
  have rest := sum_le_sum (s:=(range Q).erase i) (fun u _ => bound u)
  have other := sum_le_sum (s:=(range Q).erase j) (fun v _ => cap i v)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_range.mpr hi),
    card_erase_of_mem (mem_range.mpr hj),card_range] at rest other
  have outer := sum_erase_add (range Q) (fun u => ∑ v ∈ range Q, f u v) (mem_range.mpr hi)
  have inner := sum_erase_add (range Q) (f i) (mem_range.mpr hj)
  rw [total] at outer
  have e : Q-1+1=Q := by omega
  have eq : (Q-1)*(Q*r k M)+(Q-1)*r k M+r k M = Q*Q*r k M := by
    nlinarith only [congrArg (· * r k M) e,congrArg (· * (Q*r k M)) e]
  change A.card+r k M ≤ f i j+_
  calc
    A.card+r k M =
        (∑ u ∈ (range Q).erase i, ∑ v ∈ range Q, f u v) +
        ((∑ v ∈ (range Q).erase j, f i v)+f i j)+r k M := by
          rw [inner,outer]
    _ ≤ (Q-1)*(Q*r k M)+((Q-1)*r k M+f i j)+r k M := by
      gcongr
      · exact_mod_cast rest
      · exact_mod_cast other
    _ = _ := by rw [← eq]; ring

theorem near_optimal_grid_transport (Q p : ℕ) (hQ : 2 ≤ Q) (hp : 2 ≤ p) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∃ (M : ℕ) (A : Finset ℕ), 0 < M ∧
      Q*Q*M ≤ B*n ∧ r 3 (Q*Q*M)*n ≤ (Q*Q*M)*r 3 n ∧ r 4 n ≤ A.card ∧
      A.card = r 4 (Q*Q*M) ∧ A ⊆ Icc 1 (Q*Q*M) ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ i < Q, ∀ j < Q, ∀ T : Finset ℕ, T ⊆ Icc 1 M → (T : Set ℕ).IsAPOfLengthFree 4 →
        (p-1)*T.card ≤ p*
        ((range M).filter (fun u => 1+i*(Q*M)+j+u*Q ∈ A)).card := by
  let q := Q*Q
  have qp : 0<q := by dsimp [q]; positivity
  have qq : 2≤q := by dsimp [q]; nlinarith
  let ε := 1/((p:ℝ)*q)
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨b,budget⟩ := long_enough (θ:=1) (by norm_num) he
    (Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1≤q by omega)))
  norm_num only [one_add_one_eq_two] at budget
  refine ⟨q*q^b,Nat.mul_pos qp (pow_pos qp b),?_⟩
  intro n hn
  obtain ⟨j,hj,flat⟩ := flat_window_at qq hn budget
  let M := q^j*n
  have hm : 0<M := Nat.mul_pos (pow_pos qp _) hn
  obtain ⟨A,inside,free,card⟩ := exists_maximizer (by decide : 1<4) (q*M)
  have grow : n ≤ q*M := by
    rw [show q*M = (q*q^j)*n by dsimp [M]; ring]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos qp (pow_pos qp j))
  have scaled : q*M ≤ (q*q^b)*n := by
    calc
      q*M ≤ q*(q^b*n) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right n (Nat.pow_le_pow_right qp hj))
      _ = _ := by ring
  refine ⟨M,A,hm,scaled,?_,(r_mono (by decide) grow).trans card.le,card.symm,inside,free,?_⟩
  · change r 3 (q*M)*n ≤ (q*M)*r 3 n
    rw [show q*M = (q*q^j)*n by dsimp [M]; ring]
    have h := Nat.mul_le_mul_right n (r_mul_le (by decide : 1<3) n (q*q^j))
    convert h using 1
    ring
  intro i hi v hv T subT freeT
  have mass := flat_mass (k:=4) (by decide) qp hm flat.2
  rw [card] at mass
  have low : (p:ℝ)*(q:ℝ)*r 4 M ≤ p*A.card + r 4 M := by
    dsimp [ε] at mass
    have clean := mul_le_mul_of_nonneg_left mass (show (0:ℝ) ≤ p by positivity)
    have eq : (p:ℝ)*((1-1/((p:ℝ)*q))*q*r 4 M) = p*q*r 4 M-r 4 M := by
      field_simp
    rw [eq] at clean
    linarith
  have natlow : p*q*r 4 M ≤ p*A.card+r 4 M := by exact_mod_cast low
  have slice := grid_deficit (by decide) (show 0<Q by omega) inside free hi hv
  let H := hits A (1+i*(Q*M)+v) Q M
  change A.card+r 4 M ≤ H+q*r 4 M at slice
  have single : (p-1)*r 4 M ≤ p*H := by
    have e : p-1+1=p := by omega
    have eq := congrArg (· * r 4 M) e
    nlinarith only [Nat.mul_le_mul_left p slice,natlow,eq]
  have answer := (Nat.mul_le_mul_left (p-1) (card_le_r subT freeT)).trans single
  simpa only [H,hits,card_filter] using answer

end Erdos142.GridTransportProof

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3.H1 :=
  Erdos142.GridTransportProof.near_optimal_grid_transport

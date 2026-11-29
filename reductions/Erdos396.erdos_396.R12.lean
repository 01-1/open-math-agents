import FormalConjectures.ErdosProblems.«396»
import Mathlib

/-!
The polynomial cutoff can be paired with an exponentially small density
threshold on the primes above it. The factorial log budget and the carry
boxes adapt @mijuny's eighteen-term proof. The square cover, offset lemmas
and combination of the two ranges follow @physbuzz's reduction.
-/

namespace OMA.R_Erdos396_erdos_396_R12

open Finset Filter
open scoped Classical Topology

private noncomputable def fixedBad (w N p : ℕ) := (range N).filter (fun n => w ≤ n ∧
    n.centralBinom.factorization p < (n.descFactorial w).factorization p)

private noncomputable def smallBad (w N d : ℕ) := (range N).filter (fun n => w ≤ n ∧
    ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p)

private noncomputable def largeGood (w N d : ℕ) := (range N).filter (fun n => w ≤ n ∧
    ∀ p : ℕ, p.Prime → N < p^d → p ∣ n.descFactorial w → p ∣ n.centralBinom)

/-- Failures at a fixed prime have density zero, for each fixed width. -/
def H1 : Prop := ∀ w p K : ℕ, p.Prime → 0 < K → ∃ L, ∀ N ≥ L, K*(fixedBad w N p).card ≤ N

/-- At arbitrarily small positive cutoff exponents 1/d, infinitely many
cutoffs have more than a 2^(-floor(d/2)) fraction of endpoints supplying all
distinct large prime divisors. -/
def H2 : Prop := ∀ w : ℕ, 0 < w → ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < 2^(d/2)*(largeGood w N d).card

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

private theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
private theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

private theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
private theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

private lemma kummer_carry_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      n.centralBinom.factorization p := by
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]

private lemma mod_hit_bound (N q c : ℕ) :
    ((Finset.range N).filter (fun n => n % q = c)).card ≤ N / q + 1 := by
  refine (Finset.card_le_card_of_injOn (fun n => n / q)
    (s := (Finset.range N).filter (fun n => n % q = c))
    (t := Finset.range (N / q + 1)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro n hn
    dsimp only
    have hlt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  · intro a ha b hb hdiv
    have hma := (Finset.mem_filter.mp ha).2
    have hmb := (Finset.mem_filter.mp hb).2
    have ea := (Nat.div_add_mod a q).symm
    have eb := (Nat.div_add_mod b q).symm
    dsimp only at hdiv
    rw [hdiv, hma, ← hmb] at ea
    exact ea.trans eb.symm

private def smallDigitBox (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 => ((range (p/2+1)) ×ˢ smallDigitBox p s).image (fun z => z.1 + p*z.2)

private lemma box_size (p s : ℕ) : (smallDigitBox p s).card ≤ (p/2+1)^s := by
  induction s with
  | zero => simp [smallDigitBox]
  | succ s ih =>
    calc
      _ ≤ _ := card_image_le
      _ = (p/2+1) * (smallDigitBox p s).card := by rw [card_product,card_range]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private lemma no_carries {p n : ℕ} (hp : p.Prime) (h : ¬p ∣ n.centralBinom) (j : ℕ) :
    2*(n % p^(j+1)) < p^(j+1) := by
  by_contra! hc
  have hpow := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  have hmem : j+1 ∈ (Icc 1 (Nat.log p (2*n))).filter (fun u => p^u ≤ 2*(n%p^u)) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_log_of_pow_le hp.one_lt hpow⟩,hc⟩
  exact h (Nat.dvd_of_factorization_pos (lt_of_lt_of_le (card_pos.mpr ⟨_,hmem⟩)
    (kummer_carry_le_centralBinom hp)).ne')

private lemma drop_digit {p n : ℕ} (_hp : 0 < p) (h : ∀ j : ℕ, 2*(n%p^(j+1)) < p^(j+1)) :
    ∀ j : ℕ, 2*((n/p)%p^(j+1)) < p^(j+1) := by
  intro j
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  have hh := h (j+1)
  rw [pow_succ' p (j+1),Nat.mod_mul] at hh
  nlinarith only [hh,Nat.zero_le (n%p)]

private lemma in_box {p n : ℕ} (hp : 0 < p) (h : ∀ j : ℕ, 2*(n%p^(j+1)) < p^(j+1)) (s : ℕ) :
    n%p^s ∈ smallDigitBox p s := by
  induction s generalizing n with
  | zero => simp [smallDigitBox, Nat.mod_one]
  | succ s ih =>
    have h0 := h 0
    simp only [zero_add,pow_one] at h0
    rw [pow_succ',Nat.mod_mul]
    exact mem_image.mpr ⟨(n%p,n/p%p^s),mem_product.mpr
      ⟨mem_range.mpr (by omega),ih (drop_digit hp h)⟩,rfl⟩

private def hit (N p i : ℕ) := (range N).filter (fun n => n%p=i ∧ ¬ p ∣ n.centralBinom)

private lemma hit_size {p N : ℕ} (hp : p.Prime) (s i : ℕ) (hcut : p^(s+1) ≤ N) :
    (hit N p i).card ≤ (p/2+1)^s * (2*(N/p^(s+1))) := by
  let Q := p^(s+1)
  let residues := (smallDigitBox p s).image (fun u => i+p*u)
  let fiber := fun c => (range N).filter (fun n => n%Q=c)
  have cov : hit N p i ⊆ residues.biUnion fiber := by
    intro n hn
    obtain ⟨hnN,eq,nh⟩ := mem_filter.mp hn
    have hb := in_box hp.pos (drop_digit hp.pos (no_carries hp nh)) s
    apply mem_biUnion.mpr
    refine ⟨i+p*(n/p%p^s),mem_image_of_mem _ hb,mem_filter.mpr ⟨hnN,?_⟩⟩
    simp only [Q,pow_succ',Nat.mod_mul,eq]
  have hres : residues.card ≤ (p/2+1)^s := card_image_le.trans (box_size p s)
  have hq : 0 < N / Q := Nat.div_pos hcut (pow_pos hp.pos _)
  calc
    _ ≤ ∑ c ∈ residues, (fiber c).card := (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _c ∈ residues, (2*(N/Q)) := sum_le_sum (fun c _ => (mod_hit_bound N Q c).trans (by omega))
    _ = residues.card * (2*(N/Q)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hres

/-- Legendre’s formula bounds the first-power contributions by the log of the factorial. -/
private lemma prime_budget (N : ℕ) (_hN : 0 < N) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ)*Real.log p ≤ (N:ℝ)*Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ)*Real.log p ≤ (f.factorization p : ℝ)*Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl,Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..


private theorem exponent_bound {d s : ℕ} (hd : d ≤ s+1) :
    2^(d/2)*11^s ≤ 2*16^s := by
  let t := s/2
  let r := s%2
  have he : s=2*t+r := by dsimp [t,r]; omega
  have ht : d/2 ≤ t+1 := by dsimp [t]; omega
  calc
    _ ≤ 2^(t+1)*11^s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
    _ = 2*(2*11^2)^t*11^r := by
      conv_lhs => rw [he,pow_succ (2:ℕ),pow_add,pow_mul (11:ℕ)]
      rw [mul_pow]
      ring
    _ ≤ 2*(16^2)^t*16^r := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      (Nat.pow_le_pow_left (by decide) _)
    _ = 2*16^(2*t+r) := by rw [pow_add,pow_mul]; exact mul_assoc ..
    _ = _ := by rw [←he]

private theorem eventual_decay (w : ℕ) : ∃ S : ℕ, ∀ s ≥ S, 24*w*(s+2)*16^s ≤ 20^s := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (16:ℝ)/20) (by norm_num : (16:ℝ)/20 < 1)
  have hlin := tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : 0 ≤ (16:ℝ)/20) (by norm_num : (16:ℝ)/20 < 1)
  have hlim := (hlin.add (hpow.const_mul (2:ℝ))).const_mul (24*(w:ℝ))
  have hev : ∀ᶠ s : ℕ in atTop, (24*(w:ℝ))*((s:ℝ)*((16:ℝ)/20)^s+2*((16:ℝ)/20)^s) < 1 := by
    exact hlim.eventually (gt_mem_nhds (by simp))
  obtain ⟨S,hS⟩ := eventually_atTop.mp hev
  refine ⟨S,fun s hs => ?_⟩
  have he := hS s hs
  have hr : (((24*w*(s+2)*16^s:ℕ):ℝ)/20^s) < 1 := by
    push_cast
    rw [div_pow] at he
    convert he using 1
    ring
  have hreal := (div_lt_iff₀ (by positivity : (0:ℝ)<20^s)).mp hr
  rw [one_mul] at hreal
  exact_mod_cast hreal.le

private theorem hit_scaled {p N d w K S : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p)
    (hS : S+2 ≤ d) (hK : K=2^(d/2)) (decay : ∀ s ≥ S, 24*w*(s+2)*16^s ≤ 20^s)
    (hcut : p^d ≤ N) (i : ℕ) :
    ((6*K*w:ℕ):ℝ)*(hit N p i).card*Real.log N ≤ (N/p:ℕ)*Real.log p := by
  let s := Nat.log p N - 1
  have hdlog := Nat.le_log_of_pow_le hp.one_lt hcut
  have hs : S ≤ s := by dsimp [s]; omega
  have hslog : Nat.log p N = s+1 := by dsimp [s]; omega
  have hNpos : 0 < N := (pow_pos hp.pos d).trans_le hcut
  have hpow : p^(s+1) ≤ N := hslog ▸ Nat.pow_log_le_self p hNpos.ne'
  have hstep : 12*K*w*(s+2)*(p/2+1)^s ≤ p^s := by
    apply Nat.le_of_mul_le_mul_right (c := 20^s) _ (by positivity)
    have hf : (p/2+1)*20 ≤ 11*p := by omega
    calc
      _ = (12*K*w*(s+2))*((p/2+1)*20)^s := by rw [mul_pow]; ring
      _ ≤ (12*K*w*(s+2))*(11*p)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)
      _ = (12*w*(s+2))*(K*11^s)*p^s := by rw [mul_pow]; ring
      _ ≤ (12*w*(s+2))*(2*16^s)*p^s := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (hK ▸ exponent_bound (by omega)))
      _ = (24*w*(s+2)*16^s)*p^s := by ring
      _ ≤ 20^s*p^s := Nat.mul_le_mul_right _ (decay s hs)
      _ = _ := mul_comm ..
  have hcard : 6*K*w*(s+2)*(hit N p i).card ≤ N/p := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left (6*K*w*(s+2)) (hit_size hp s i hpow)
      _ = (12*K*w*(s+2)*(p/2+1)^s)*(N/p^(s+1)) := by ring
      _ ≤ p^s*(N/p^(s+1)) := Nat.mul_le_mul_right _ hstep
      _ ≤ _ := by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le (N/p) (p^s)
  have hupper : N < p^(s+2) := by
    simpa [hslog] using (Nat.lt_pow_succ_log_self hp.one_lt N)
  have hlog : Real.log N ≤ ((s:ℝ)+2)*Real.log p := by
    have := Real.log_le_log (by exact_mod_cast hNpos)
      (show (N:ℝ) ≤ (p:ℝ)^(s+2) by exact_mod_cast hupper.le)
    simpa [Real.log_pow] using this
  have hc : ((6*K*w:ℕ):ℝ)*((s:ℝ)+2)*(hit N p i).card ≤ (N/p:ℕ) := by exact_mod_cast hcard
  calc
    _ ≤ ((6*K*w:ℕ):ℝ)*(hit N p i).card*(((s:ℝ)+2)*Real.log p) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = ((6*K*w:ℕ):ℝ)*((s:ℝ)+2)*(hit N p i).card*Real.log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hp.one_le))

private noncomputable def below (w N T : ℕ) := (range N).filter (fun n => w ≤ n ∧ ∃ p : ℕ,
    p.Prime ∧ p ≤ T ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p)

private theorem finite_cutoff (fixed : H1) (w T K : ℕ) (hK : 0 < K) :
    ∃ L, ∀ N ≥ L, K * (below w N T).card ≤ N := by
  let P := (range (T+1)).filter Nat.Prime
  let J := K*(T+1)
  have hJ : 0 < J := by dsimp [J]; positivity
  let lim := fun p : ℕ => if hp : p.Prime then (fixed w p J hp hJ).choose else 0
  refine ⟨P.sup lim,?_⟩
  intro N hN
  have each (p) (hpP : p ∈ P) : J*(fixedBad w N p).card ≤ N := by
    have hp := (mem_filter.mp hpP).2
    have hl := (le_sup (f := lim) hpP).trans hN
    simp only [lim,dif_pos hp] at hl
    exact (fixed w p J hp hJ).choose_spec N hl
  have cov : below w N T ⊆ P.biUnion (fixedBad w N) := by
    intro n hn
    obtain ⟨hnN,hw,p,hp,hT,hbad⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,mem_filter.mpr ⟨hnN,hw,hbad⟩⟩
  have total : (K*(below w N T).card)*(T+1) ≤ N*(T+1) := calc
    _ = J*(below w N T).card := by dsimp [J]; ring
    _ ≤ J * ∑ p ∈ P, (fixedBad w N p).card := Nat.mul_le_mul_left _ ((card_le_card cov).trans card_biUnion_le)
    _ = ∑ p ∈ P, J*(fixedBad w N p).card := mul_sum ..
    _ ≤ ∑ _p ∈ P, N := sum_le_sum each
    _ = N*P.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left N ((card_filter_le ..).trans_eq (card_range ..))
  exact Nat.le_of_mul_le_mul_right total (by omega)

private theorem few_small_failures (fixed : H1) (w : ℕ) (hw : 0<w) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ L, ∀ N ≥ L, (2*2^(d/2))*(smallBad w N d).card ≤ N := by
  obtain ⟨S,decay⟩ := eventual_decay w
  refine ⟨S+2,?_⟩
  intro d hd
  let K : ℕ := 2^(d/2)
  let T := max 20 (6*K*w)
  have hK : 0<K := by dsimp [K]; positivity
  have hT : w < T := by
    have hh : 6*K*w ≤ T := le_max_right _ _
    nlinarith
  obtain ⟨L, hsmall⟩ := finite_cutoff fixed w T (6*K) (by positivity)
  refine ⟨max L 2,?_⟩
  intro N hN
  have hN₂ : 2 ≤ N := by omega
  have logpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨E,he,hE⟩ := square_cover N T w (by omega)
  have eBudget : (6*K)*E.card ≤ N := calc
    _ ≤ (6*K)*(w*(N/T)) := Nat.mul_le_mul_left _ he
    _ = (N/T)*(6*K*w) := by ring
    _ ≤ (N/T)*T := Nat.mul_le_mul_left _ (le_max_right _ _)
    _ ≤ _ := Nat.div_mul_le_self ..
  let P := N.factorial.primeFactors.filter (fun p => T < p ∧ p^d ≤ N)
  let U := fun i => P.biUnion (fun p => hit N p i)
  let B := (range w).biUnion U
  have per (i : ℕ) : (6*K*w)*(U i).card ≤ N := by
    have hcard : ((U i).card : ℝ) ≤ ∑ p ∈ P, ((hit N p i).card : ℝ) := by exact_mod_cast card_biUnion_le
    have each (p) (hpP : p ∈ P) := hit_scaled (w:=w) (K:=K)
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hpP).1)
      (show 20 ≤ p from (le_max_left 20 (6*K*w)).trans (mem_filter.mp hpP).2.1.le) hd rfl decay
      (mem_filter.mp hpP).2.2 i
    have hmul : (((6*K*w:ℕ):ℝ)*(U i).card)*Real.log N ≤ N*Real.log N := calc
      _ ≤ ((6*K*w:ℕ):ℝ)*(∑ p ∈ P, ((hit N p i).card:ℝ))*Real.log N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) logpos.le
      _ = ∑ p ∈ P, ((6*K*w:ℕ):ℝ)*(hit N p i).card*Real.log N := by rw [mul_sum,sum_mul]
      _ ≤ _ := sum_le_sum each
      _ ≤ _ := prime_budget N (by omega) P (filter_subset ..)
    exact_mod_cast (le_of_mul_le_mul_right hmul logpos)
  have bBudget : (6*K)*B.card ≤ N := by
    have hh : ((6*K)*B.card)*w ≤ N*w := calc
      _ = (6*K*w)*B.card := by ring
      _ ≤ (6*K*w)*(∑ i ∈ range w, (U i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range w, (6*K*w)*(U i).card := mul_sum ..
      _ ≤ ∑ _i ∈ range w, N := sum_le_sum (fun i _ => per i)
      _ = _ := by simp [mul_comm]
    exact Nat.le_of_mul_le_mul_right hh hw
  change (2*K)*(smallBad w N d).card ≤ N
  have cov : smallBad w N d ⊆ below w N T ∪ E ∪ B := by
    intro n hn
    obtain ⟨hnN,hwn,p,hp,hcut,hlt⟩ := mem_filter.mp hn
    by_cases hsmallp : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnN,hwn,p,hp,hsmallp,hlt⟩))
    have hnz := (Nat.descFactorial_pos.mpr hwn).ne'
    by_cases hsq : 2 ≤ (n.descFactorial w).factorization p
    · obtain ⟨i,hi,hv⟩ := square_offset hp w hwn (by omega) ((hp.pow_dvd_iff_le_factorization hnz).mpr hsq)
      exact mem_union_left _ (mem_union_right _ (hE n (mem_range.mp hnN) hwn i hi p (by omega) hv))
    have hdv := Nat.dvd_of_factorization_pos (show (n.descFactorial w).factorization p ≠ 0 by omega)
    obtain ⟨i,hi,hdiv⟩ := divisor_offset hp w hdv
    have hpp : p ≤ N := (Nat.le_of_dvd (show 0 < n-i by omega) hdiv).trans
      ((Nat.sub_le n i).trans (mem_range.mp hnN).le)
    have hpP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,Nat.dvd_factorial hp.pos hpp,Nat.factorial_ne_zero _⟩,by omega,hcut⟩
    have notD : ¬ p ∣ n.centralBinom := by
      intro dv
      have := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' dv
      omega
    obtain ⟨k,hk⟩ := hdiv
    have heq : n = i+p*k := by omega
    have hm : n%p = i := by rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,hpP,mem_filter.mpr ⟨hnN,hm,notD⟩⟩⟩)
  have bound := (card_le_card cov).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) (B.card)))
  have sm := hsmall N (by omega)
  have total := Nat.mul_le_mul_left (6*K) bound
  simp only [Nat.mul_add] at total
  nlinarith only [sm,eBudget,bBudget,total]

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro fixed big k
  let w := k+1
  change ∃ n : ℕ, n.descFactorial w ∣ n.centralBinom
  have hw : 0 < w := by dsimp [w]; omega
  obtain ⟨d₀, small⟩ := few_small_failures fixed w hw
  obtain ⟨d,hd,many⟩ := big w hw d₀
  obtain ⟨L,thin⟩ := small d hd
  let K : ℕ := 2^(d/2)
  have hK : 0 < K := by dsimp [K]; positivity
  let T := 2*K*w
  obtain ⟨N,hN,thick⟩ := many (max L (T^d))
  have slim : (2*K)*(smallBad w N d).card ≤ N := thin N (by omega)
  change N < K*(largeGood w N d).card at thick
  obtain ⟨E,cap,exc⟩ := square_cover N T w (by dsimp [T]; positivity)
  have squareBudget : (2*K)*E.card ≤ N := calc
    _ ≤ (2*K)*(w*(N/T)) := Nat.mul_le_mul_left _ cap
    _ = N/T*T := by dsimp [T]; ring
    _ ≤ N := Nat.div_mul_le_self ..
  by_contra none
  have covered : largeGood w N d ⊆ smallBad w N d ∪ E := by
    intro n h
    obtain ⟨hn,hwn,large⟩ := mem_filter.mp h
    have hNn := mem_range.mp hn
    have nz := (Nat.descFactorial_pos.mpr hwn).ne'
    have cz := (Nat.centralBinom_pos n).ne'
    have bad : ¬ (n.descFactorial w).factorization ≤ n.centralBinom.factorization :=
      fun le => none ⟨n,(Nat.factorization_le_iff_dvd nz cz).mp le⟩
    have ex : ∃ p, n.centralBinom.factorization p < (n.descFactorial w).factorization p := by
      by_contra! all
      exact bad all
    obtain ⟨p,hp⟩ := ex
    have pos : 0 < (n.descFactorial w).factorization p := by omega
    have prime : p.Prime := by
      by_contra notPrime
      exact pos.ne' (Nat.factorization_eq_zero_of_not_prime _ notPrime)
    by_cases cut : p^d ≤ N
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hwn,p,prime,cut,hp⟩)
    have above : T < p := by
      by_contra! le
      have power := Nat.pow_le_pow_left le d
      omega
    have supply := prime.factorization_pos_of_dvd cz (large p prime (by omega) (Nat.dvd_of_factorization_pos pos.ne'))
    have sq := (prime.pow_dvd_iff_le_factorization nz).mpr (show 2 ≤ (n.descFactorial w).factorization p by omega)
    have hwT : w ≤ T := by dsimp [T]; nlinarith
    obtain ⟨i,hi,dv⟩ := square_offset prime w hwn (by omega) sq
    exact mem_union_right _ (exc n hNn hwn i hi p above dv)
  have cards := (card_le_card covered).trans (card_union_le ..)
  have total := Nat.mul_le_mul_left (2*K) cards
  rw [Nat.mul_add] at total
  simp only [Nat.mul_assoc] at total slim squareBudget
  omega

end OMA.R_Erdos396_erdos_396_R12

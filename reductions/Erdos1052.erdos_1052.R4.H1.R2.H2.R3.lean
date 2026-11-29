import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2
/-!
# Prime intervals for unitary perfect numbers

Credit: @OortCloudd

For every k there is a d > 0 such that only finitely many unitary perfect
numbers have all their prime divisors covered by k intervals [x,x^(1+1/d)].
The integer formulation uses p^d ≤ x^(d+1). Interval endpoints may vary
with the number. In particular, a bound on the number of occupied dyadic
intervals suffices for the full finiteness conjecture. This reduces the
uniform exponent bound to counts of intervals occupied by simple and by
repeated primes. Whether these counts admit uniform bounds remains open.

We use the bounded-prime-count finiteness theorem of Subbarao and Warren
through the parent library and the unitary divisor-sum product formula.
-/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3

/-- A uniform bound on the number of dyadic intervals containing a prime
whose exponent in the unitary perfect number is one. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p => n.factorization p=1)).image Nat.log2).card≤K

/-- A uniform bound on the number of dyadic intervals containing a prime
whose exponent in the unitary perfect number is greater than one. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p => n.factorization p≠1)).image Nat.log2).card≤K

section


/-- A product with a bounded number of integer weights cannot approach 1/2
strictly from above. The weights and their underlying primes may vary. -/
private lemma gap_above_half (k : ℕ) : ∃ δ : ℚ, 0<δ ∧ ∀ (S : Finset ℕ) (w : ℕ → ℕ),
    S.card≤k → (∀ p∈S,0<w p) →
    1/2 < ∏ p∈S, (w p:ℚ)/((w p:ℚ)+1) →
    1/2+δ ≤ ∏ p∈S, (w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction k with
  | zero =>
    refine ⟨1/2,by norm_num,?_⟩
    intro S w small _ _
    rw [Finset.card_eq_zero.mp (by omega : S.card=0)]
    norm_num
  | succ k ih =>
    obtain ⟨δ,dp,ind⟩ := ih
    obtain ⟨R,rb⟩ := exists_nat_gt (2/δ)
    have rpos : (0:ℚ)<(R:ℚ) := lt_trans (by positivity : (0:ℚ)<2/δ) rb
    let M := (R+1)^(k+1)
    have mp : (0:ℚ)<M := by dsimp [M]; positivity
    refine ⟨min (δ/2) (1/(2*M)),lt_min (by positivity) (by positivity),?_⟩
    intro S w card pos low
    let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
    change 1/2<∏ p∈S,f p at low
    have le1 (p : ℕ) : f p≤1 := (div_le_one (by positivity)).mpr (by linarith)
    by_cases large : ∃ p∈S, R<w p
    · obtain ⟨p,hp,wp⟩ := large
      let T := S.erase p
      let V := ∏ q∈T,f q
      have split : (∏ q∈S,f q)=f p*V := (Finset.mul_prod_erase _ _ hp).symm
      have vpos : 0≤V := Finset.prod_nonneg (fun q _ => by dsimp [f]; positivity)
      have vmax : V≤1 := Finset.prod_le_one (fun q _ => by dsimp [f]; positivity) (fun q _ => le1 q)
      have fmax := mul_le_mul_of_nonneg_right (le1 p) vpos
      rw [one_mul] at fmax
      rw [split] at low
      have tc : T.card≤k := by have z := Finset.card_erase_add_one hp; change (S.erase p).card≤k; omega
      have vb := ind T w tc (fun q hq => pos q (Finset.mem_erase.mp hq).2) (low.trans_le fmax)
      change 1/2+δ≤V at vb
      have rwp : (R:ℚ) < w p := by exact_mod_cast wp
      have loss : 1/((w p:ℚ)+1) ≤ δ/2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        have z := (div_lt_iff₀ dp).mp rb
        nlinarith [mul_le_mul_of_nonneg_right rwp.le dp.le]
      have fm : f p=1-1/((w p:ℚ)+1) := by dsimp [f]; field_simp; ring
      change 1/2+min (δ/2) (1/(2*M))≤∏ p∈S,f p
      rw [split,fm]
      have lossV := mul_le_mul_of_nonneg_left vmax (by positivity : 0≤1/((w p:ℚ)+1))
      nlinarith only [vb,loss,lossV,min_le_left (δ/2) (1/(2*(M:ℚ)))]
    · push Not at large
      let A := ∏p∈S,w p
      let B := ∏p∈S,(w p+1)
      have bp : 0<B := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
      have bound : B≤M := calc
        _ ≤ ∏ _p∈S,(R+1) := Finset.prod_le_prod' (fun p hp => Nat.succ_le_succ (large p hp))
        _ = (R+1)^S.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) card
      have rat : (∏p∈S,f p)=(A:ℚ)/B := by simp [f,A,B,Finset.prod_div_distrib]
      rw [rat] at low
      have bpq : (0:ℚ)<B := by exact_mod_cast bp
      have gt := (lt_div_iff₀ bpq).mp low
      have integer : B<2*A := by exact_mod_cast (show (B:ℚ)<2*A by linarith)
      have unit : (B:ℚ)+1≤2*A := by exact_mod_cast integer
      have scale : 1/(2*(M:ℚ))≤1/(2*(B:ℚ)) := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 2 bound)
      change 1/2+min (δ/2) (1/(2*M))≤∏ p∈S,f p
      rw [rat]
      apply (add_le_add le_rfl ((min_le_right _ _).trans scale)).trans
      apply (le_div_iff₀ bpq).mpr
      have cancel : (1/(2*(B:ℚ)))*(B:ℚ)=1/2 := by field_simp
      nlinarith only [unit,cancel]

private lemma inverse_product_loss (S : Finset ℕ) (w : ℕ → ℕ) :
    1-(∑ p∈S,1/((w p:ℚ)+1)) ≤ ∏ p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S np ih =>
    rw [Finset.sum_insert np,Finset.prod_insert np]
    let s := ∑q∈S,1/((w q:ℚ)+1)
    have nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have z := mul_le_mul_of_nonneg_left ih (by positivity : 0≤(w p:ℚ)/((w p:ℚ)+1))
    have r : (w p:ℚ)/((w p:ℚ)+1)=1-1/((w p:ℚ)+1) := by field_simp; ring
    apply le_trans _ z
    rw [r]
    change 1-(1/((w p:ℚ)+1)+s)≤_
    nlinarith [mul_nonneg nn (by positivity : 0≤1/((w p:ℚ)+1))]

private lemma reciprocal_mass_of_remaining (k : ℕ) :
    ∃ δ : ℚ, 0<δ ∧ ∀ (S T : Finset ℕ) (w : ℕ → ℕ), S.card≤k → T.Nonempty →
    (∀ p∈S∪T,0<w p) →
    (∏ p∈S,(w p:ℚ)/((w p:ℚ)+1))*(∏ p∈T,(w p:ℚ)/((w p:ℚ)+1))=1/2 →
    δ≤∑p∈T,1/((w p:ℚ)+1) := by
  classical
  obtain ⟨δ,dp,gap⟩ := gap_above_half k
  refine ⟨δ,dp,?_⟩
  intro S T w sc ne pos bal
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  let V := ∏p∈S,f p
  let Y := ∏p∈T,f p
  change V*Y=1/2 at bal
  have fp (p : ℕ) (hp : p∈S∪T) : 0<f p := div_pos (by exact_mod_cast pos p hp) (by positivity)
  have fl (p : ℕ) : f p<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have vp : 0<V := Finset.prod_pos (fun p hp => fp p (Finset.mem_union_left _ hp))
  have vm : V≤1 := Finset.prod_le_one (fun p hp => (fp p (Finset.mem_union_left _ hp)).le) (fun p _ => (fl p).le)
  have y1 : Y<1 := by
    have z := Finset.prod_lt_prod_of_nonempty (s:=T) (f:=f) (g:=fun _ => (1:ℚ))
      (fun p hp => fp p (Finset.mem_union_right _ hp)) (fun p _ => fl p) ne
    simpa [Y] using z
  have vhalf : 1/2<V := by nlinarith only [bal,mul_pos vp (sub_pos.mpr y1)]
  have vb := gap S w sc (fun p hp => pos p (Finset.mem_union_left _ hp)) vhalf
  change 1/2+δ≤V at vb
  let m := ∑p∈T,1/((w p:ℚ)+1)
  have mn : 0 ≤ m := Finset.sum_nonneg (fun _ _ => by positivity)
  have loss : 1-m≤Y := inverse_product_loss T w
  nlinarith only [vb,bal,mul_le_mul_of_nonneg_left loss vp.le,mul_le_mul_of_nonneg_right vm mn]

/-- The reciprocal mass of any collection of primes in one dyadic band.
This uses the elementary primorial bound from the central binomial coefficient. -/
theorem prime_reciprocal_dyadic_band (S : Finset ℕ) {j : ℕ} (hj : 0<j)
    (hp : ∀ p ∈ S, p.Prime) (band : ∀ p ∈ S, 2^j≤p ∧ p<2^(j+1)) :
    (∑ p ∈ S, (1:ℚ)/p) ≤ 4/(j:ℚ) := by
  classical
  let X := 2^(j+1)
  have sub : S ⊆ (Finset.range (X+1)).filter Nat.Prime := by
    intro p sp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (band p sp).2),hp p sp⟩
  have bound : 2^(j*S.card) ≤ 2^(4*2^j) := calc
    _ = ∏ p ∈ S, 2^j := by simp [pow_mul]
    _ ≤ ∏ p ∈ S,p := Finset.prod_le_prod' (fun p sp => (band p sp).1)
    _ ≤ primorial X := Finset.prod_le_prod_of_subset_of_one_le' sub
      (fun p h _ => (Finset.mem_filter.mp h).2.one_lt.le)
    _ ≤ 4^X := primorial_le_four_pow X
    _ = _ := by dsimp [X]; rw [show (4:ℕ)=2^2 by decide,←pow_mul,pow_succ]; congr 1; ring
  have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  calc
    _ ≤ ∑ _p ∈ S, (1:ℚ)/(2:ℚ)^j := Finset.sum_le_sum (fun p sp =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (band p sp).1))
    _ = (S.card:ℚ)/(2:ℚ)^j := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hj)).mpr
      rw [mul_comm (S.card:ℚ)]
      exact_mod_cast c

/-- A logarithmically short shell has uniformly small reciprocal prime mass. -/
theorem prime_reciprocal_short_shell (S : Finset ℕ) {b d : ℕ} (hd : 0<d) (hdb : d≤b)
    (hp : ∀ p ∈ S, p.Prime) (band : ∀ p ∈ S, 2^b≤p ∧ p<2^(b+3+b/d)) :
    (∑ p ∈ S, (1:ℚ)/p) ≤ 16/(d:ℚ) := by
  classical
  let I := Finset.Ico b (b+3+b/d)
  have map (p : ℕ) (sp : p∈S) : p.log2 ∈ I := by
    have nonzero := (hp p sp).ne_zero
    have ⟨lo,hi⟩ := band p sp
    have lt : p.log2 < b+3+b/d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (((Nat.le_log2 nonzero).mp (le_refl p.log2)).trans_lt hi)
    exact Finset.mem_Ico.mpr ⟨(Nat.le_log2 nonzero).mpr lo,lt⟩
  have slice (j : ℕ) (ji : j ∈ I) :
      (∑ p ∈ S.filter (fun p => p.log2=j),(1:ℚ)/p) ≤ 4/(b:ℚ) := by
    have lo := (Finset.mem_Ico.mp ji).1
    apply (prime_reciprocal_dyadic_band _ (by omega : 0<j)
      (fun p sp => hp p (Finset.mem_filter.mp sp).1) ?_).trans
    · exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0<b by omega)) (by exact_mod_cast lo)
    · intro p sp
      obtain ⟨sp,e⟩ := Finset.mem_filter.mp sp
      rw [←e]
      exact ⟨(Nat.le_log2 (hp p sp).ne_zero).mp (le_refl _),Nat.lt_log2_self⟩
  have summ := Finset.sum_le_sum slice
  rw [Finset.sum_fiberwise_of_maps_to map] at summ
  have card : I.card=3+b/d := by dsimp [I]; rw [Nat.card_Ico, Nat.add_assoc, Nat.add_sub_cancel_left]
  have total : (∑ _ ∈ I, (4:ℚ)/b) = ((3+b/d:ℕ):ℚ)*4/b := by
    simp [card,mul_div_assoc]
  rw [total] at summ
  apply summ.trans
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0<b by omega)) (by exact_mod_cast hd)).mpr
  have div := Nat.div_mul_le_self b d
  have arithmetic : (3+b/d)*4*d ≤ 16*b := by nlinarith
  exact_mod_cast arithmetic


private lemma bounded_when_prime_bases_small (L : ℕ) : ∃ U : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → (∀ p∈n.primeFactors, p≤L) → n≤U := by
  classical
  have finite := OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (L+1)
  obtain ⟨U,ub⟩ := finite.bddAbove
  refine ⟨U,?_⟩
  intro n h cap
  have sub : n.primeFactors ⊆ Finset.range (L+1) := fun p hp => Finset.mem_range.mpr (by have := cap p hp; omega)
  have card := Finset.card_le_card sub
  rw [Finset.card_range] at card
  exact ub ⟨h,card⟩

private lemma inverse_weight_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p∈n.primeFactors, ((p^(n.factorization p):ℕ):ℚ)/(((p^(n.factorization p):ℕ):ℚ)+1))=1/2 := by
  have num := Nat.prod_primeFactors_pow_factorization h.2.ne'
  have den := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have den' : (∏ p∈n.primeFactors,(p^(n.factorization p)+1))=2*n := by simpa only [Nat.add_comm] using den
  rw [Finset.prod_div_distrib]
  have eq1 := congrArg (Nat.cast : ℕ → ℚ) num
  have eq2 := congrArg (Nat.cast : ℕ → ℚ) den'
  push_cast at eq1 eq2
  push_cast
  rw [←eq1,eq2]
  have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
  field_simp

private lemma bounded_of_low_mass_cover (C : ℕ → Prop) (I : ℕ → ℕ → ℕ → Prop) (top : ℕ → ℕ)
    (nest : ∀ d e b p, 0<d → d≤e → I e b p → I d b p)
    (upper : ∀ d b p, 0<d → I d b p → p≤top b)
    (light : ∀ η : ℚ, 0<η → ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S, I d b p) →
      (∑ p∈S,(1:ℚ)/p)≤η)
    (k L : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ A : Finset ℕ, A.card≤k → (∀ p∈n.primeFactors, p≤L ∨ ∃ b∈A,I d b p) → n≤U := by
  classical
  induction k generalizing L with
  | zero =>
    obtain ⟨U,cap⟩ := bounded_when_prime_bases_small L
    refine ⟨1,U,by decide,?_⟩
    intro n _ h A ac cov
    have empty := Finset.card_eq_zero.mp (by omega : A.card=0)
    apply cap h
    intro p hp
    simpa [empty] using cov p hp
  | succ k ih =>
    obtain ⟨δ,dp,gap⟩ := reciprocal_mass_of_remaining (L+1)
    let η : ℚ := δ/(k+2)
    have ηp : 0<η := div_pos dp (by positivity)
    obtain ⟨D,dpD,small⟩ := light η ηp
    let L' := max L ((Finset.range D).sup top)
    obtain ⟨d,V,pd,ind⟩ := ih L'
    obtain ⟨V₀,smallbases⟩ := bounded_when_prime_bases_small L
    let e := max d D
    refine ⟨e,max V V₀,pd.trans_le (le_max_left ..),?_⟩
    intro n hc h A ac cov
    by_cases base : ∃ b∈A,b<D
    · obtain ⟨b,hb,low⟩ := base
      apply le_trans _ (le_max_left ..)
      apply ind hc h (A.erase b)
      · have := Finset.card_erase_add_one hb
        omega
      · intro p hp
        rcases cov p hp with pl | ⟨c,cm,cp⟩
        · exact Or.inl (pl.trans (le_max_left ..))
        by_cases eq : c=b
        · subst c
          have ub := upper e b p (dpD.trans_le (le_max_right ..)) cp
          exact Or.inl (ub.trans ((Finset.le_sup (f:=top) (Finset.mem_range.mpr low)).trans (le_max_right ..)))
        · exact Or.inr ⟨c,Finset.mem_erase.mpr ⟨eq,cm⟩,nest d e c p pd (le_max_left ..) cp⟩
    · push Not at base
      by_cases allsmall : ∀ p∈n.primeFactors,p≤L
      · exact (smallbases h allsmall).trans (le_max_right ..)
      push Not at allsmall
      let S := n.primeFactors.filter (fun p => p≤L)
      let T := n.primeFactors.filter (fun p => ¬p≤L)
      let w := fun p : ℕ => p^(n.factorization p)
      have sc : S.card≤L+1 := by
        have sub : S⊆Finset.range (L+1) := fun _ hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        simpa using Finset.card_le_card sub
      obtain ⟨p,pm,large⟩ := allsmall
      have ne : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨pm,by omega⟩⟩
      have pos (q : ℕ) (qm : q∈S∪T) : 0<w q := by
        have qn : q∈n.primeFactors := (Finset.mem_union.mp qm).elim (fun z => (Finset.mem_filter.mp z).1) (fun z => (Finset.mem_filter.mp z).1)
        exact pow_pos (Nat.prime_of_mem_primeFactors qn).pos _
      have balance := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p≤L) (fun p => (w p:ℚ)/((w p:ℚ)+1))
      have lower := gap S T w sc ne pos (balance.trans (inverse_weight_balance h))
      have assign (q : ℕ) (hq : q∈T) : ∃ b∈A, I e b q :=
        (cov q (Finset.mem_filter.mp hq).1).resolve_left (Finset.mem_filter.mp hq).2
      choose! B memB fits using assign
      have row (b : ℕ) (hb : b∈A) : (∑ q∈T.filter (fun q => B q=b),(1:ℚ)/q)≤η := by
        apply small hc h e b (le_max_right ..) (base b hb) _
          (fun _ hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨tm,eq⟩ := Finset.mem_filter.mp hq
        exact eq ▸ fits q tm
      have total := Finset.sum_le_sum row
      rw [Finset.sum_fiberwise_of_maps_to memB] at total
      have upperT : (∑q∈T,1/((w q:ℚ)+1))≤∑q∈T,(1:ℚ)/q := by
        apply Finset.sum_le_sum
        intro q hq
        have qm := (Finset.mem_filter.mp hq).1
        have pp := Nat.prime_of_mem_primeFactors qm
        have ep := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qm)
        have qw : q≤w q := by simpa [w] using Nat.pow_le_pow_right pp.pos (show 1≤n.factorization q from ep)
        apply one_div_le_one_div_of_le (by exact_mod_cast pp.pos)
        exact_mod_cast (show q≤w q+1 by omega)
      have low := lower.trans (upperT.trans total)
      simp only [Finset.sum_const,nsmul_eq_mul] at low
      have cq : (A.card:ℚ)≤(k:ℚ)+1 := by exact_mod_cast ac
      have high := mul_le_mul_of_nonneg_right cq ηp.le
      have product : ((k:ℚ)+2)*η=δ := by dsimp [η]; field_simp
      exfalso
      nlinarith only [low,high,product,ηp]

/-- A common positive relative width in dyadic exponents suffices for
finiteness when only a bounded number of intervals are occupied. -/
theorem bounded_of_dyadic_shell_cover (k : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → ∀ A : Finset ℕ, A.card≤k →
    (∀ p∈n.primeFactors, ∃ b∈A, 2^b≤p ∧ p<2^(b+3+b/d)) → n≤U := by
  classical
  let I := fun (d b p : ℕ) => 2^b≤p ∧ p<2^(b+3+b/d)
  let top := fun b : ℕ => 2^(b+3+b)
  have nest (d e b p : ℕ) (_ : 0<d) (de : d≤e) (hp : I e b p) : I d b p := by
    exact ⟨hp.1,hp.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.div_le_div_left de (by omega)) _))⟩
  have upper (d b p : ℕ) (_ : 0<d) (hp : I d b p) : p≤top b := by
    exact hp.2.le.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.div_le_self ..) _))
  have light (η : ℚ) (ηp : 0<η) : ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, True → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S,I d b p) → (∑p∈S,(1:ℚ)/p)≤η := by
    obtain ⟨D,hi⟩ := exists_nat_gt (16/η)
    have dp : (0:ℚ)<D := (by positivity : (0:ℚ)<16/η).trans hi
    have dn : 0<D := by exact_mod_cast dp
    refine ⟨D,dn,?_⟩
    intro n _ _ d b dd db S sub cap
    apply (prime_reciprocal_short_shell S dn db (fun p hp => Nat.prime_of_mem_primeFactors (sub hp))
      (fun p hp => nest D d b p dn dd (cap p hp))).trans
    exact (div_le_iff₀ dp).mpr (by have := (div_lt_iff₀ ηp).mp hi; linarith)
  obtain ⟨d,U,dp,bound⟩ := bounded_of_low_mass_cover (fun _=>True) I top nest upper light k 0
  refine ⟨d,U,dp,?_⟩
  intro n h A ac cov
  exact bound trivial h A ac (fun p hp => Or.inr (cov p hp))

/-- Allow each of at most k moving intervals to extend from x to
x^(1+1/d). For some positive d depending only on k, only finitely many unitary
perfect numbers have their prime divisors covered this way. -/
theorem bounded_of_prime_power_intervals (k : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → ∀ A : Finset ℕ, A.card≤k →
    (∀ p∈n.primeFactors, ∃ x∈A, x≤p ∧ p^d≤x^(d+1)) → n≤U := by
  obtain ⟨d,U,dp,bound⟩ := bounded_of_dyadic_shell_cover k
  refine ⟨d,U,dp,?_⟩
  intro n h A ac cov
  apply bound h (A.image Nat.log2) (Finset.card_image_le.trans ac)
  intro p hp
  obtain ⟨x,hx,xp,px⟩ := cov p hp
  have xn : x≠0 := by
    intro eq
    rw [eq,zero_pow (by omega)] at px
    have := pow_pos (Nat.prime_of_mem_primeFactors hp).pos d
    omega
  have lo := ((Nat.le_log2 xn).mp (le_refl x.log2)).trans xp
  have topx := Nat.lt_log2_self (n:=x)
  have lower : 2^(p.log2*d)≤p^d := by
    rw [pow_mul]; exact Nat.pow_le_pow_left ((Nat.le_log2 (Nat.prime_of_mem_primeFactors hp).ne_zero).mp (le_refl _)) _
  have upp : x^(d+1)<2^((x.log2+1)*(d+1)) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left topx (by omega)
  have idx := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lower.trans_lt (px.trans_lt upp))
  have mul : p.log2*d < (x.log2+3+x.log2/d)*d := by
    have v := Nat.mod_add_div x.log2 d
    have rem := Nat.mod_lt x.log2 dp
    nlinarith only [idx,v,rem,dp]
  have cut := (Nat.lt_of_mul_lt_mul_right mul)
  exact ⟨x.log2,Finset.mem_image.mpr ⟨x,hx,rfl⟩,lo,(Nat.lt_log2_self (n:=p)).trans_le
    (Nat.pow_le_pow_right (by decide) (show p.log2+1≤x.log2+3+x.log2/d by omega))⟩

private lemma count_supported_successors (N S : Finset ℕ) (j : ℕ)
    (odd : ∀ p ∈ S, Odd p) (cut : ∀ p ∈ S, p ≤ 2^(j+1))
    (supp : ∀ p ∈ S, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ N) :
    S.card ≤ (j+1)^(N.card+1) := by
  classical
  let T := insert 2 N
  let half := fun p : ℕ => (p+1)/2
  let code := fun p : ℕ => fun q : T =>
    (⟨(half p).factorization q % (j+1), Nat.mod_lt _ (by omega)⟩ : Fin (j+1))
  have twice (p : ℕ) (hp : p ∈ S) : 2*half p=p+1 := by
    obtain ⟨u,hu⟩ := odd p hp
    dsimp [half]
    omega
  have bound (p q : ℕ) (hp : p ∈ S) : (half p).factorization q < j+1 := by
    by_cases qp : q.Prime
    · have dy := cut p hp
      have e := twice p hp
      rw [pow_succ] at dy
      have pow_le : q^((half p).factorization q) ≤ half p :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (half p) q)
      have exp : 2^((half p).factorization q) ≤ 2^j :=
        ((Nat.pow_le_pow_left qp.two_le _).trans pow_le).trans (by omega)
      have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ qp]
  have zero (p q : ℕ) (hp : p ∈ S) (hq : q ∉ T) : (half p).factorization q=0 := by
    by_contra e
    have mem : q ∈ (half p).primeFactors := Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr e
    have q2 : q ≠ 2 := fun h => hq (h ▸ Finset.mem_insert_self _ _)
    apply hq
    apply Finset.mem_insert_of_mem
    apply supp p hp q (Nat.prime_of_mem_primeFactors mem) q2
    rw [←twice p hp]
    exact (Nat.dvd_of_mem_primeFactors mem).mul_left _
  have inj : Set.InjOn code (S : Set ℕ) := by
    intro p hp r hr heq
    have t := twice p hp
    have u := twice r hr
    have eq : half p = half r := by
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro q
      by_cases hq : q ∈ T
      · have eq := congrArg Fin.val (congrFun heq ⟨q,hq⟩)
        simpa only [code,Nat.mod_eq_of_lt (bound p q hp),Nat.mod_eq_of_lt (bound r q hr)] using eq
      · rw [zero p q hp hq,zero r q hr hq]
    omega
  have card := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.univ) code
    (fun p _ => Finset.mem_univ _) inj
  have ct : T.card ≤ N.card+1 := Finset.card_insert_le _ _
  exact (show S.card ≤ (j+1)^T.card by simpa [Fintype.card_fun] using card).trans
    (Nat.pow_le_pow_right (by omega) ct)

private lemma successor_band_count_of_terminal_count (P L : Finset ℕ) (g : ℕ → ℕ)
    (pos : ∀ p ∈ P, 2<p) (j bound : ℕ)
    (terminal_bound : ∀ U : Finset ℕ, U ⊆ L → (∀ p ∈ U, p≤2^(j+1)) → U.card ≤ bound)
    (child : ∀ p ∈ P\L, g p ∈ P ∧ 2*(g p-1) ≤ p-1)
    (unique : Set.InjOn g (↑(P\L) : Set ℕ)) :
    (P.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ bound := by
  classical
  let A := P.filter (fun p => p ≤ 2^(j+1))
  let R := P.filter (fun p => p ≤ 2^j)
  let B := P.filter (fun p => 2^j<p ∧ p≤2^(j+1))
  let U := A.filter (fun p => p ∈ L)
  let V := A.filter (fun p => p ∉ L)
  have splitL : U.card+V.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p∈L)
  have a : A.filter (fun p => p≤2^j) = R := by
    ext p
    have d : 2^j≤2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [A,R,Finset.mem_filter]
    constructor <;> rintro ⟨h,t⟩
    · exact ⟨h.1,t⟩
    · exact ⟨⟨h,t.trans d⟩,t⟩
  have b : A.filter (fun p => ¬p≤2^j) = B := by
    ext p
    simp [A,B,and_assoc,and_comm]
  have splitB := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p≤2^j)
  rw [a,b] at splitB
  have lo := terminal_bound U
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have sub (p : ℕ) (hp : p ∈ V) : p ∈ P\L := by
    obtain ⟨ha,nl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).1,nl⟩
  have map (p : ℕ) (hp : p ∈ V) : g p ∈ R := by
    obtain ⟨gp,l⟩ := child p (sub p hp)
    have cut := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have gpPos := pos _ gp
    have pPos := pos _ (Finset.mem_sdiff.mp (sub p hp)).1
    rw [pow_succ] at cut
    exact Finset.mem_filter.mpr ⟨gp,by omega⟩
  have card := Finset.card_le_card_of_injOn (s:=V) (t:=R) g map
    (fun x hx y hy e => unique (sub x hx) (sub y hy) e)
  change B.card ≤ _
  omega

/-- The successor forest of simple odd prime factors has at most
(j+1)^(k+1) vertices in a dyadic band if all repeated odd primes belong
to a set of size k. The balance equation forces every chosen child to
divide n and prevents two distinct parents from choosing the same child. -/
theorem ordinary_primes_per_band_of_repeated_set {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (N : Finset ℕ)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ N → n.factorization p = 1) (j : ℕ) :
    (((n.primeFactors.erase 2).filter (fun p => p ∉ N)).filter
      (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ (j+1)^(N.card+1) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p∉N)
  let F := fun p : ℕ => 1+p^n.factorization p
  let C := fun p : ℕ => ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∉N ∧ q∣p+1
  let g := fun p : ℕ => if t : C p then t.choose else 1
  let L := P.filter (fun p => ¬C p)
  have data (p : ℕ) (pm : p ∈ P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ F p=p+1 := by
    obtain ⟨ez,nN⟩ := Finset.mem_filter.mp pm
    obtain ⟨p2,pf⟩ := Finset.mem_erase.mp ez
    exact ⟨pf,Nat.prime_of_mem_primeFactors pf,p2,by simp [F,simple p pf p2 nN,add_comm]⟩
  have pos (p : ℕ) (pm : p∈P) : 2<p := by
    obtain ⟨_,pp,p2,_⟩ := data p pm
    have := pp.two_le
    omega
  have edge (p : ℕ) (pm : p∈P\L) : (g p).Prime ∧ g p≠2 ∧ g p∉N ∧ g p∣p+1 := by
    obtain ⟨m,nl⟩ := Finset.mem_sdiff.mp pm
    have c : C p := by by_contra nc; exact nl (Finset.mem_filter.mpr ⟨m,nc⟩)
    simpa only [g,dif_pos c] using c.choose_spec
  have bal : (∏p∈n.primeFactors,F p)=2*n := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have belongs (p : ℕ) (pm : p∈P\L) : g p∈P := by
    obtain ⟨pp,p2,nN,dvd⟩ := edge p pm
    obtain ⟨pf,_,_,form⟩ := data p (Finset.mem_sdiff.mp pm).1
    rw [←form] at dvd
    have total := dvd.trans (Finset.dvd_prod_of_mem F pf)
    rw [bal] at total
    have dn := (pp.dvd_mul.mp total).resolve_left
      (fun dt => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dt))
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr
      ⟨pp,dn,h.2.ne'⟩⟩,nN⟩
  apply successor_band_count_of_terminal_count P L g pos j
  · intro U sub cut
    refine count_supported_successors N U j ?_ cut ?_
    · intro p hp
      obtain ⟨_,pp,p2,_⟩ := data p (Finset.mem_filter.mp (sub hp)).1
      exact pp.odd_of_ne_two p2
    · intro p hp q qp q2 dvd
      by_contra nN
      exact (Finset.mem_filter.mp (sub hp)).2 ⟨q,qp,q2,nN,dvd⟩
  · intro p pm
    refine ⟨belongs p pm,?_⟩
    obtain ⟨cp,c2,_,cd⟩ := edge p pm
    obtain ⟨_,pp,p2,_⟩ := data p (Finset.mem_sdiff.mp pm).1
    have two : 2∣p+1 := by obtain ⟨i,hi⟩ := pp.odd_of_ne_two p2; omega
    have cop := (Nat.coprime_primes Nat.prime_two cp).mpr c2.symm
    have lo := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd two cd)
    have := cp.two_le
    omega
  · intro x hx y hy same
    by_contra ne
    obtain ⟨cp,c2,cN,dx⟩ := edge x hx
    obtain ⟨_,_,_,dy⟩ := edge y hy
    obtain ⟨xf,_,_,fx⟩ := data x (Finset.mem_sdiff.mp hx).1
    obtain ⟨yf,_,_,fy⟩ := data y (Finset.mem_sdiff.mp hy).1
    rw [←fx] at dx
    rw [←fy,←same] at dy
    have subset : ({x,y}:Finset ℕ) ⊆ n.primeFactors := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact xf
      · exact yf
    have pair := Finset.prod_dvd_prod_of_subset _ _ F subset
    rw [Finset.prod_pair ne,bal] at pair
    have sq : (g x)^2 ∣ 2*n := by simpa only [pow_two] using (mul_dvd_mul dx dy).trans pair
    have nz : 2*n≠0 := mul_ne_zero (by decide) h.2.ne'
    have exp := (cp.pow_dvd_iff_le_factorization nz).mp sq
    have n2 : ¬g x∣2 := fun dv => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp dv)
    rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd n2,zero_add] at exp
    have one := simple (g x) (data _ (belongs x hx)).1 c2 cN
    omega

/-- A uniform bound including the repeated primes and 2 itself. -/
theorem all_primes_per_band_of_repeated_set {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (N : Finset ℕ) (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ N → n.factorization p = 1)
    {k : ℕ} (cap : N.card≤k) (j : ℕ) :
    (n.primeFactors.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤
      (k+2)*(j+1)^(k+1) := by
  classical
  let A := n.primeFactors.filter (fun p => 2^j<p ∧ p≤2^(j+1))
  let B := ((n.primeFactors.erase 2).filter (fun p => p ∉ N)).filter
      (fun p => 2^j<p ∧ p≤2^(j+1))
  have sub : A ⊆ B ∪ insert 2 N := by
    intro p hp
    obtain ⟨pf,band⟩ := Finset.mem_filter.mp hp
    by_cases t : p ∈ insert 2 N
    · exact Finset.mem_union_right _ t
    · apply Finset.mem_union_left
      simp only [Finset.mem_insert,not_or] at t
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨t.1,pf⟩,t.2⟩,band⟩
  have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have r := Finset.card_insert_le 2 N
  have t := (ordinary_primes_per_band_of_repeated_set h N simple j).trans
    (Nat.pow_le_pow_right (by omega) (show N.card+1≤k+1 by omega))
  have one : 1 ≤ (j+1)^(k+1) := Nat.one_le_pow _ _ (by omega)
  change B.card ≤ _ at t
  change A.card ≤ _
  nlinarith [Nat.mul_le_mul_left (k+1) one]

/-- The total reciprocal mass above a cutoff tends uniformly to zero over
unitary perfect numbers with a bounded number of repeated odd primes.
Their values and their multiplicities may vary freely. -/
theorem uniform_prime_reciprocal_tail_of_bounded_repeated (k : ℕ) {ε : ℝ} (εpos : 0<ε) :
    ∃ H : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n → ∀ N : Finset ℕ, N.card≤k →
      (∀ p ∈ n.primeFactors, p≠2 → p∉N → n.factorization p=1) →
      (∑ p ∈ n.primeFactors.filter (fun p => H<p), (1:ℝ)/p) < ε := by
  classical
  let f := fun i : ℕ => (i:ℝ)^(k+1)*(1/2:ℝ)^i*(2*(k+2))
  have summ : Summable f :=
    (summable_pow_mul_geometric_of_norm_lt_one (k+1) (r:=(1/2:ℝ)) (by norm_num)).mul_right _
  obtain ⟨F,vanish⟩ := summable_iff_vanishing_norm.mp summ ε εpos
  let t := F.sup id+1
  refine ⟨2^t,?_⟩
  intro n h N cap simple
  let S := n.primeFactors.filter (fun p => 2^t<p)
  let b := fun p : ℕ => (p-1).log2+1
  let I := S.image b
  have band (p : ℕ) (hp : p ∈ S) :
      2^((p-1).log2)<p ∧ p≤2^((p-1).log2+1) := by
    have pp := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have lo := (Nat.le_log2 (by omega : p-1≠0)).mp (le_refl (p-1).log2)
    have hi := Nat.lt_log2_self (n:=p-1)
    omega
  have dis : Disjoint I F := Finset.disjoint_left.mpr (by
    intro i hi fi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have gt := (Finset.mem_filter.mp hp).2
    have le := (band p hp).2
    have low : t < b p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (show 2^t<2^(b p) from gt.trans_le le)
    have := Finset.le_sup (f:=id) fi
    dsimp [t] at low
    change b p ≤ F.sup id at this
    omega)
  have bound (i : ℕ) (hi : i ∈ I) :
      (∑ p ∈ S.filter (fun p => b p=i), (1:ℝ)/p) ≤ f i := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    let j := (p-1).log2
    let A := S.filter (fun r => b r=b p)
    have j_eq (r : ℕ) (hr : r ∈ A) : (r-1).log2=j :=
      Nat.add_right_cancel (Finset.mem_filter.mp hr).2
    have sub : A ⊆ n.primeFactors.filter (fun r => 2^j<r ∧ r≤2^(j+1)) := by
      intro r hr
      obtain ⟨sr,_⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp sr).1, j_eq r hr ▸ band r sr⟩
    have count := (Finset.card_le_card sub).trans (all_primes_per_band_of_repeated_set h N simple cap j)
    have term (r : ℕ) (hr : r∈A) : (1:ℝ)/r ≤ (1/2:ℝ)^j := by
      rw [div_pow,one_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Finset.mem_filter.mp (sub hr)).2.1.le
    calc
      _ ≤ ∑ r ∈ A, (1/2:ℝ)^j := Finset.sum_le_sum term
      _ = A.card*(1/2:ℝ)^j := by simp
      _ ≤ ((k:ℝ)+2)*((j:ℝ)+1)^(k+1)*(1/2:ℝ)^j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast count
      _ = f (b p) := by dsimp [f,b,j]; push_cast; rw [pow_succ]; ring
  have sm := Finset.sum_le_sum bound
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem b hp)] at sm
  have nonneg : 0≤∑ i ∈ I,f i := Finset.sum_nonneg (by intro i _; dsimp [f]; positivity)
  exact sm.trans_lt (by simpa [Real.norm_eq_abs,abs_of_nonneg nonneg] using vanish I dis)

theorem uniform_prime_tail_of_repeated_count (k : ℕ) {ε : ℝ} (εpos : 0<ε) :
    ∃ H : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      ((n.primeFactors.erase 2).filter (fun p => p^2 ∣ n)).card ≤ k →
      (∑ p ∈ n.primeFactors.filter (fun p => H<p), (1:ℝ)/p) < ε := by
  obtain ⟨H,bound⟩ := uniform_prime_reciprocal_tail_of_bounded_repeated k εpos
  refine ⟨H,fun {n} h cap => bound h _ cap ?_⟩
  intro p pf p2 outside
  have pp := Nat.prime_of_mem_primeFactors pf
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  have small : ¬2≤n.factorization p := fun large => outside (Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨p2,pf⟩,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr large⟩)
  omega


/-- For boundedly many repeated odd primes, the intervals covering all the
simple odd primes may have any prescribed upper-end function. Neither the
repeated primes nor the interval endpoints are fixed in advance. -/
theorem bounded_repeated_and_simple_intervals (r k : ℕ) (F : ℕ → ℕ) :
    ∃ U : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      ((n.primeFactors.erase 2).filter (fun p => p^2∣n)).card≤r →
      (∃ A : Finset ℕ, A.card≤k ∧ ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 →
        ∃ b∈A, b≤p ∧ p≤F b) → n≤U := by
  classical
  let C := fun n : ℕ => ((n.primeFactors.erase 2).filter (fun p => p^2∣n)).card≤r
  let I := fun (_ b p : ℕ) => b≤p ∧ p ≤ max b (F b)
  have light (η : ℚ) (ηp : 0<η) : ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S,I d b p) → (∑p∈S,(1:ℚ)/p)≤η := by
    obtain ⟨H,tail⟩ := uniform_prime_tail_of_repeated_count r (by exact_mod_cast ηp : (0:ℝ)<(η:ℝ))
    refine ⟨H+1,by omega,?_⟩
    intro n nr h d b _ hb S sub fits
    have inside : S ⊆ n.primeFactors.filter (fun p => H<p) :=
      fun p hp => Finset.mem_filter.mpr ⟨sub hp,hb.trans (fits p hp).1⟩
    have m := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℝ)/p) inside
      (fun _ _ _ => by positivity)).trans (tail h nr).le
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact m
  obtain ⟨d,U,_,bound⟩ := bounded_of_low_mass_cover C I (fun b => max b (F b))
    (fun _ _ _ _ _ _ z => z) (fun _ _ _ _ z => z.2) light (k+r+1) 0
  refine ⟨U,?_⟩
  rintro n h nr ⟨A,ac,cover⟩
  let N := (n.primeFactors.erase 2).filter (fun p => p^2∣n)
  apply bound nr h (insert 2 (A∪N))
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_union_le ..).trans (Nat.add_le_add ac nr)) 1)
  · intro p pf
    apply Or.inr
    by_cases p2 : p=2
    · subst p; exact ⟨_,Finset.mem_insert_self ..,le_rfl,le_max_left ..⟩
    by_cases sq : p^2∣n
    · have pn : p∈N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,pf⟩,sq⟩
      exact ⟨p,Finset.mem_insert_of_mem (Finset.mem_union_right _ pn),le_rfl,le_max_left ..⟩
    have pp := Nat.prime_of_mem_primeFactors pf
    have positive := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    have e := (pp.pow_dvd_iff_le_factorization h.2.ne').not.mp sq
    obtain ⟨b,bm,lo,up⟩ := cover p pf p2 (by omega)
    exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_union_left _ bm),lo,up.trans (le_max_right ..)⟩

private lemma choose_ordered_cover (far : ℕ → ℕ → Prop) (P : Finset ℕ)
    (self : ∀ x∈P, ¬far x x) :
    ∃ T ⊆ P, (∀ x∈T, ∀ y∈T, x<y → far x y) ∧
      ∀ p∈P, ∃ x∈T, x≤p ∧ ¬far x p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · let x := P.min' ne
      have xm : x∈P := P.min'_mem ne
      let R := P.filter (far x)
      have rx : x∉R := fun m => self x xm (Finset.mem_filter.mp m).2
      obtain ⟨T,sub,sep,cov⟩ := ih R ((Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr ⟨x,xm,rx⟩)
        (fun p hp => self p (Finset.mem_filter.mp hp).1)
      refine ⟨insert x T,Finset.insert_subset xm (sub.trans (Finset.filter_subset ..)),?_,?_⟩
      · intro a ha b hb ab
        rcases Finset.mem_insert.mp ha with rfl | at'
        · rcases Finset.mem_insert.mp hb with rfl | bt
          · omega
          · exact (Finset.mem_filter.mp (sub bt)).2
        · rcases Finset.mem_insert.mp hb with rfl | bt
          · exact (not_lt_of_ge (P.min'_le a (Finset.mem_filter.mp (sub at')).1) ab).elim
          · exact sep a at' b bt ab
      · intro p hp
        by_cases outside : far x p
        · obtain ⟨a,am,lo,up⟩ := cov p (Finset.mem_filter.mpr ⟨hp,outside⟩)
          exact ⟨a,Finset.mem_insert_of_mem am,lo,up⟩
        · exact ⟨x,Finset.mem_insert_self ..,P.min'_le p hp,outside⟩
    · have nil := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      simp

/-- For all unitary perfect numbers, sufficiently large candidates have
many prime divisors separated by a fixed power greater than one. -/
theorem power_separated_primes_of_large (k : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → U<n →
    ∃ T ⊆ n.primeFactors, k<T.card ∧ ∀ x∈T, ∀ y∈T, x<y → x^(d+1)<y^d := by
  obtain ⟨d,U,dp,bound⟩ := bounded_of_prime_power_intervals k
  refine ⟨d,U,dp,?_⟩
  intro n h large
  obtain ⟨T,sub,sep,cov⟩ := choose_ordered_cover (fun x y => x^(d+1)<y^d) n.primeFactors
    (fun p hp => not_lt_of_ge (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.le_succ d)))
  refine ⟨T,sub,?_,sep⟩
  by_contra! small
  exact (not_le_of_gt large) (bound h T small (fun p hp => by simpa only [not_lt] using cov p hp))

/-- With boundedly many repeated odd primes, arbitrarily many separated simple
odd primes must already occur below a cutoff independent of the candidate.
The prescribed separation and the starting point can both be arbitrary. -/
theorem separated_simple_primes_below_of_repeated_count (r k L : ℕ) (F : ℕ → ℕ) :
    ∃ B U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ((n.primeFactors.erase 2).filter (fun p => p^2∣n)).card≤r → U<n →
      ∃ T ⊆ n.primeFactors, k<T.card ∧
        (∀ p∈T, p≠2 ∧ n.factorization p=1 ∧ L<p ∧ p≤B) ∧
        (∀ x∈T, ∀ y∈T, x<y → F x<y) := by
  classical
  by_contra! fail
  have bad (b : ℕ) := fail b b
  choose N good rep large misses using bad
  let G (b : ℕ) := max (max L (N b)) (max b (F b))
  obtain ⟨U,cap⟩ := bounded_repeated_and_simple_intervals r (k+2) G
  let n := N U
  let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1 ∧ L<p ∧ p≤U)
  obtain ⟨T,sub,sep,cov⟩ := choose_ordered_cover (fun x y => max x (F x)<y) P
    (fun x _ => not_lt_of_ge (le_max_left ..))
  have subset : T ⊆ n.primeFactors := sub.trans (Finset.filter_subset ..)
  have small : T.card≤k := by
    by_contra! many
    have neg := misses U T subset many (fun p hp => (Finset.mem_filter.mp (sub hp)).2)
    obtain ⟨x,hx,y,hy,xy,le⟩ := neg
    exact (not_lt_of_ge le) ((le_max_right ..).trans_lt (sep x hx y hy xy))
  apply (not_le_of_gt (large U))
  apply cap (good U) (rep U)
  refine ⟨insert 0 (insert U T),?_,?_⟩
  · have h₁ := Finset.card_insert_le 0 (insert U T)
    have h₂ := Finset.card_insert_le U T
    omega
  · intro p hp p2 ps
    by_cases lo : p≤L
    · exact ⟨0,Finset.mem_insert_self ..,Nat.zero_le _,lo.trans ((le_max_left ..).trans (le_max_left ..))⟩
    by_cases hi : U<p
    · have pn : p≤N U := Nat.le_of_dvd (good U).2 (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨U,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hi.le,pn.trans ((le_max_right ..).trans (le_max_left ..))⟩
    obtain ⟨x,hx,xp,up⟩ := cov p (Finset.mem_filter.mpr ⟨hp,p2,ps,by omega,by omega⟩)
    exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),xp,(le_of_not_gt up).trans (le_max_right ..)⟩


/-- Bounding the number of occupied dyadic prime intervals is enough for
finiteness, even if individual intervals contain arbitrarily many primes. -/
theorem finite_of_occupied_dyadic_bands (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.image Nat.log2).card≤k}.Finite := by
  obtain ⟨d,U,_,bound⟩ := bounded_of_dyadic_shell_cover k
  apply (Set.finite_Iic U).subset
  rintro n ⟨h,card⟩
  apply bound h (n.primeFactors.image Nat.log2) card
  intro p hp
  refine ⟨p.log2,Finset.mem_image_of_mem _ hp,(Nat.le_log2 (Nat.prime_of_mem_primeFactors hp).ne_zero).mp (le_refl _),?_⟩
  exact (Nat.lt_log2_self (n:=p)).trans_le (Nat.pow_le_pow_right (by decide) ((show p.log2+1≤p.log2+3 by omega).trans (Nat.le_add_right _ _)))

/-- The complete conjecture holds exactly when the count of occupied
dyadic prime intervals is uniformly bounded. -/
theorem finite_unitary_perfect_iff_dyadic_bands :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔ ∃ k : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → (n.primeFactors.image Nat.log2).card≤k := by
  constructor
  · intro fin
    obtain ⟨k,bound⟩ := (fin.image (fun n => (n.primeFactors.image Nat.log2).card)).bddAbove
    exact ⟨k,fun n h => bound ⟨n,h,rfl⟩⟩
  · rintro ⟨k,bound⟩
    exact (finite_of_occupied_dyadic_bands k).subset (fun n h => ⟨h,bound n h⟩)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H2 := by
  rintro ⟨A,simple⟩ ⟨B,repeated⟩
  have fin := finite_unitary_perfect_iff_dyadic_bands.mpr (show ∃ k : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → (n.primeFactors.image Nat.log2).card≤k from by
    refine ⟨A+B,?_⟩
    intro n h
    have eq := Finset.filter_union_filter_not_eq (fun p => n.factorization p=1) n.primeFactors
    have ub := Finset.card_union_le ((n.primeFactors.filter (fun p => n.factorization p=1)).image Nat.log2)
      ((n.primeFactors.filter (fun p => ¬n.factorization p=1)).image Nat.log2)
    rw [← Finset.image_union,eq] at ub
    exact ub.trans (Nat.add_le_add (simple n h) (repeated n h)))
  obtain ⟨K,bound⟩ := (fin.image (padicValNat 2)).bddAbove
  exact ⟨K,fun n h => bound ⟨n,h,rfl⟩⟩

end
end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3

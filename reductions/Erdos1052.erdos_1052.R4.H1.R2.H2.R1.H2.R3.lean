import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1
/-!
# Whole prime-power components and unitary divisors

Credit: @OortCloudd. The chain block estimates and partition adapt
@Pixelstorm44's work on simple primes in PR 44637. Here the vertices are full prime powers.
Euler's theorem terminates every chain even for composite vertices. A half-shift coprime to its
complement contains all its prime powers in full. These full components are
disjoint across coprime rows. Boundedly many remaining rows imply finiteness.
A weighted product bound also forces positive mass away from 3 when 16 divides n.
-/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R3
/-- A block records its least base and the reciprocal of its abundancy. -/
private structure Block where
  base : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

private def Block.weight (w : Block) : ℚ := (w.v : ℚ) / w.u
private def cap (r : ℕ) := 2^r*(r+1)
private def Block.Good (w : Block) : Prop :=
  0 < w.v ∧ w.v < w.u ∧ w.u ≤ cap w.base ∧ w.base*(w.u-w.v) ≤ 2*w.u

private theorem weight_pos {w : Block} (h : w.Good) : 0 < w.weight := by
  unfold Block.weight
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.1.trans h.2.1)

private theorem weight_lt {w : Block} (h : w.Good) : w.weight < 1 := by
  unfold Block.weight
  apply (div_lt_one (by exact_mod_cast h.1.trans h.2.1 : (0:ℚ)<w.u)).mpr
  exact_mod_cast h.2.1

private theorem weighted_loss (L : List Block) (T : ℕ)
    (hg : ∀ w ∈ L, w.Good) (hb : ∀ w ∈ L, T ≤ w.base) :
    (T : ℚ)*(1-(L.map Block.weight).prod) ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have good := hg w (by simp)
    have tail := ih (fun x hx => hg x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    have one := weight_lt good
    have pos := weight_pos good
    have hd : T*(w.u-w.v) ≤ 2*w.u :=
      (Nat.mul_le_mul_right _ (hb w (by simp))).trans good.2.2.2
    have huv := good.2.1.le
    have hd' : (T : ℚ)*((w.u:ℚ)-w.v) ≤ 2*w.u  := by
      have hh : (T:ℚ)*((w.u-w.v:ℕ):ℚ) ≤ 2*w.u := by exact_mod_cast hd
      simpa only [Nat.cast_sub huv] using hh
    have wu : (0:ℚ)<w.u := by exact_mod_cast good.1.trans good.2.1
    have piece : (T:ℚ)*(1-w.weight) ≤ 2 := by
      unfold Block.weight
      apply (le_of_mul_le_mul_right (a := (w.u:ℚ)) _ wu)
      field_simp
      nlinarith
    have loss := mul_le_mul_of_nonneg_left tail pos.le
    have mulLen := mul_le_mul_of_nonneg_right one.le (show (0:ℚ) ≤ 2*L.length by positivity)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [piece,loss,mulLen]

private theorem block_bound (k M : ℕ) : ∃ B : ℕ, ∀ (L : List Block) (a b : ℕ),
    L.length ≤ k → 0 < a → a ≤ M → 0 < b → b ≤ M →
    (∀ w ∈ L, w.Good) → (L.map Block.weight).prod = (a : ℚ)/b →
    ∀ w ∈ L, w.base ≤ B := by
  induction k generalizing M with
  | zero =>
    refine ⟨0, fun L a b hk _ _ _ _ _ _ w hw => ?_⟩
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp_all
  | succ k ih =>
    let T := 2*(k+1)*M+1
    obtain ⟨B,hB⟩ := ih (M*cap T)
    refine ⟨max T B, fun L a b hk ha ham hb hbm hg E w hw => ?_⟩
    have hsmall : ∃ x ∈ L, x.base ≤ T := by
      by_contra! hl
      have ht := weighted_loss L T hg (fun x hx => (hl x hx).le)
      rw [E] at ht
      have prodlt : (L.map Block.weight).prod < 1 := by
        have leone (K : List Block) (g : ∀ x ∈ K, x.Good) : (K.map Block.weight).prod ≤ 1 := by
          induction K with
          | nil => simp
          | cons y K ih =>
            have gy := g y (by simp)
            simp only [List.map_cons,List.prod_cons]
            exact (mul_le_mul_of_nonneg_left (ih (fun z hz => g z (by simp [hz]))) (weight_pos gy).le).trans (by simpa using (weight_lt gy).le)
        rw [((List.perm_cons_erase hw).map Block.weight).prod_eq]
        simp only [List.map_cons,List.prod_cons]
        exact (mul_le_mul_of_nonneg_left (leone _ (fun z hz => hg z (List.mem_of_mem_erase hz))) (weight_pos (hg w hw)).le).trans_lt (by simpa using weight_lt (hg w hw))
      rw [E] at prodlt
      have bp : (0:ℚ)<b := by exact_mod_cast hb
      have hab : a < b := by exact_mod_cast (div_lt_one bp).mp prodlt
      have ht' := mul_le_mul_of_nonneg_right ht bp.le
      field_simp at ht'
      have diff : (T:ℚ)*b ≤ (T:ℚ)*a+2*L.length*b := by nlinarith only [ht']
      have hh : T*b ≤ T*a+2*L.length*b := by exact_mod_cast diff
      have h1 := Nat.mul_le_mul_left T (show a+1 ≤ b by omega)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hbm
      dsimp only [T] at *
      nlinarith only [hh,h1,h2]
    obtain ⟨x,hx,xs⟩ := hsmall
    by_cases he : w = x
    · exact he ▸ xs.trans (le_max_left _ _)
    have gx := hg x hx
    have cx : x.u ≤ cap T := gx.2.2.1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) xs) (by omega))
    have E' := (List.perm_cons_erase hx).map Block.weight
    have ee := E'.prod_eq
    simp only [List.map_cons,List.prod_cons] at ee
    have ux : (0:ℚ)<x.u := by exact_mod_cast gx.1.trans gx.2.1
    have vx : (0:ℚ)<x.v := by exact_mod_cast gx.1
    have bp : (0:ℚ)<b := by exact_mod_cast hb
    have rem : ((L.erase x).map Block.weight).prod = ((a*x.u:ℕ):ℚ)/(b*x.v:ℕ) := by
      rw [E] at ee
      change (a:ℚ)/b = ((x.v:ℚ)/x.u) * ((L.erase x).map Block.weight).prod at ee
      push_cast
      field_simp at ee ⊢
      nlinarith only [ee]
    apply le_trans _ (le_max_right _ _)
    exact hB (L.erase x) (a*x.u) (b*x.v) (by rw [List.length_erase_of_mem hx]; omega)
      (Nat.mul_pos ha (gx.1.trans gx.2.1)) (Nat.mul_le_mul ham cx)
      (Nat.mul_pos hb gx.1) (Nat.mul_le_mul hbm (gx.2.1.le.trans cx))
      (fun z hz => hg z (List.mem_of_mem_erase hz)) rem w ((List.mem_erase_of_ne he).mpr hw)


private def node (r j : ℕ) := 2^j*(r-1)+1
private def unitWeight (p : ℕ) : ℚ := (p:ℚ)/(p+1)
private def starts (P : Finset ℕ) := P.filter (fun p => (p+1)/2 ∉ P)

private lemma node_zero {r : ℕ} (hr : 1 ≤ r) : node r 0 = r := by
  simp [node]; omega
private lemma node_step (r j : ℕ) : node r (j+1)+1 = 2*node r j := by
  simp [node,pow_succ]; ring
private lemma node_inj {r : ℕ} (hr : 2 ≤ r) : StrictMono (node r) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp : 0 < 2^j*(r-1) := Nat.mul_pos (by positivity) (by omega)
  have := node_step r j
  dsimp [node] at *
  omega
private def chainBlock (r j : ℕ) : Block := ⟨r,2^j*(r+1),node r j⟩
private lemma chain_good {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) : (chainBlock r j).Good := by
  have hr1 : r-1+1 = r := by omega
  have hp : 0 < (2:ℕ)^j := by positivity
  have eq := congrArg ((2^j) * ·) hr1
  have eq' : 2^j*(r+1) = (2^j*(r-1)+1)+(2*2^j-1) := by
    have hh : 2*2^j-1+1=2*2^j := by omega
    nlinarith only [eq,hh]
  change 0 < 2^j*(r-1)+1 ∧ 2^j*(r-1)+1 < 2^j*(r+1) ∧ 2^j*(r+1) ≤ 2^r*(r+1) ∧ _
  refine ⟨by omega, by omega, Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj), ?_⟩
  change r*(2^j*(r+1)-(2^j*(r-1)+1)) ≤ 2*(2^j*(r+1))
  have cancel : 2^j*(r+1)-(2^j*(r-1)+1) = 2*2^j-1 := by omega
  rw [cancel]
  nlinarith only [Nat.mul_le_mul_left r (Nat.sub_le (2*2^j) 1),Nat.zero_le (2^j)]

private lemma chain_weight {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    ∏ t ∈ Finset.range (j+1), unitWeight (node r t) = (chainBlock r j).weight := by
  induction j with
  | zero => simp [chainBlock,Block.weight,node_zero (by omega : 1 ≤ r),unitWeight]
  | succ j ih =>
    rw [Finset.prod_range_succ,ih]
    have step : (node r (j+1):ℚ)+1 = 2*(node r j:ℚ) := by exact_mod_cast node_step r j
    simp only [chainBlock, Block.weight,unitWeight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [step]
    have hpos : (0:ℚ)<node r j := by exact_mod_cast (show 0 < node r j by simp [node])
    field_simp



private theorem component_stop (P : Finset ℕ) {r : ℕ} (hr : r ∈ P) (big : 2 < r)
    (odd : Odd r) (sep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.Coprime b) :
    node r r.totient ∉ P := by
  have modr := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have eq := (modr.mul_right (r-1)).add_right 1
  have dv : r ∣ node r r.totient := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [node,Nat.ModEq,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ r),Nat.mod_self] using eq
  have tot : 0 < r.totient := Nat.totient_pos.mpr (by omega)
  have lt : r < node r r.totient := by
    calc r = node r 0 := (node_zero (by omega)).symm
         _ < node r r.totient := node_inj (by omega : 2 ≤ r) tot
  intro mem
  have cop := sep r hr _ mem lt.ne
  have one := Nat.eq_one_of_dvd_coprimes cop (dvd_refl r) dv
  omega

private theorem chain_partition (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p ∧ Odd p)
    (sep : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → r.Coprime s) :
    ∃ L : List Block, L.length ≤ (starts P).card ∧ (∀ w ∈ L, w.Good) ∧
      (L.map Block.weight).prod = ∏ p ∈ P, unitWeight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let r := P.min' hne
      have hr : r ∈ P := P.min'_mem hne
      obtain ⟨big,odd⟩ := hP r hr
      have lo : 2 ≤ r := by omega
      have minr : ∀ p ∈ P, r ≤ p := fun p hp => P.min'_le _ hp
      have absent := component_stop P hr big odd sep
      have stop : ∃ t, node r t ∉ P := ⟨r.totient, absent⟩
      let t := Nat.find stop
      have miss : node r t ∉ P := Nat.find_spec stop
      have upper : t ≤ r := (Nat.find_min' stop absent).trans (Nat.totient_le r)
      have before : ∀ j < t, node r j ∈ P := fun j hj => not_not.mp (Nat.find_min stop hj)
      have root0 := node_zero (r := r) (by omega)
      have ht : 0 < t := by
        by_contra! h
        have zt : t=0 := by omega
        exact miss (by simpa only [zt,root0] using hr)
      let C := (Finset.range t).image (node r)
      have sub : C ⊆ P := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact before _ (Finset.mem_range.mp hj)
      have rootC : r ∈ C := root0 ▸ Finset.mem_image_of_mem (node r) (Finset.mem_range.mpr ht)
      let Q := P \ C
      have strict : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h =>
        (Finset.mem_sdiff.mp (h.symm ▸ hr)).2 rootC⟩
      obtain ⟨L,len,good,prod⟩ := ih Q strict (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)
        (fun p hp q hq => sep p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1)
      have roots : starts Q ⊆ (starts P).erase r := by
        intro p h
        obtain ⟨hp,hn⟩ := Finset.mem_filter.mp h
        obtain ⟨hpP,hpC⟩ := Finset.mem_sdiff.mp hp
        refine Finset.mem_erase.mpr ⟨fun e => hpC (e ▸ rootC), Finset.mem_filter.mpr ⟨hpP, ?_⟩⟩
        intro hpred
        have predC : (p+1)/2 ∈ C := by
          by_contra hno
          exact hn (Finset.mem_sdiff.mpr ⟨hpred,hno⟩)
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp predC
        have step := node_step r j
        have po := Nat.odd_iff.mp (hP _ hpP).2
        have next : node r (j+1) = p := by omega
        have hlt := Finset.mem_range.mp hj
        by_cases hit : j+1=t
        · exact miss (by simpa [← hit,next] using hpP)
        · exact hpC (next ▸ Finset.mem_image_of_mem (node r) (Finset.mem_range.mpr (by omega : j+1<t)))
      have rstart : r ∈ starts P := Finset.mem_filter.mpr ⟨hr, fun h => by have := minr _ h; omega⟩
      let j := t-1
      have tj : t=j+1 := by dsimp [j]; omega
      have rootLen := Finset.card_le_card roots
      rw [Finset.card_erase_of_mem rstart] at rootLen
      have nonzero := Finset.card_pos.mpr (show (starts P).Nonempty from ⟨r,rstart⟩)
      have cg := chain_good (r := r) (j := j) lo (by omega)
      refine ⟨chainBlock r j :: L, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | h
        · exact cg
        · exact good _ h
      · have cw : ∏ p ∈ C, unitWeight p = (chainBlock r j).weight := by
          dsimp only [C]
          rw [Finset.prod_image (node_inj lo).injective.injOn,tj]
          exact chain_weight lo j
        simp only [List.map_cons,List.prod_cons,prod,← cw]
        exact (mul_comm _ _).trans (Finset.prod_sdiff sub)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst P
      exact ⟨[],by simp,by simp,by simp⟩


private def single (z : ℕ) : Block := ⟨z,z+1,z⟩
private lemma single_good {z : ℕ} (hz : 0 < z) : (single z).Good := by
  have hp : 1 ≤ (2:ℕ)^z := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) z)
  refine ⟨hz,Nat.lt_succ_self _,?_,?_⟩
  · change z+1 ≤ 2^z*(z+1)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (z+1) hp
  · change z*((z+1)-z) ≤ 2*(z+1)
    simp; omega


private abbrev oddBases (n : ℕ) := n.primeFactors.erase 2
private abbrev comp (n p : ℕ) := p ^ n.factorization p
private abbrev halfRow (n p : ℕ) := (comp n p+1)/2
private abbrev components (n : ℕ) := (oddBases n).image (comp n)

/-- Odd components whose half-shift shares a prime with the complementary factor of n. -/
private abbrev sharedRows (n : ℕ) : Finset ℕ :=
  (oddBases n).filter (fun p => ¬(halfRow n p).Coprime (n / halfRow n p))

private lemma component_data {n p : ℕ} (hn : n ≠ 0) (pm : p ∈ oddBases n) :
    2 < comp n p ∧ Odd (comp n p) := by
  obtain ⟨p2,pf⟩ := Finset.mem_erase.mp pm
  have pr := Nat.prime_of_mem_primeFactors pf
  have ep := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors pf)
  have le : p ≤ comp n p := by
    simpa using Nat.pow_le_pow_right pr.pos (show 1 ≤ n.factorization p from ep)
  have := pr.two_le
  exact ⟨by omega,(pr.odd_of_ne_two p2).pow⟩

private lemma component_separated {n x y : ℕ} (hx : x ∈ components n) (hy : y ∈ components n)
    (ne : x ≠ y) : x.Coprime y := by
  obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp hy
  have dif : p ≠ q := fun h => ne (h ▸ rfl)
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp pm).2)
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp qm).2)).mpr dif).pow_left _).pow_right _

private lemma row_product {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n) :
    n = halfRow n p * ∏ r ∈ n.primeFactors.erase p, (comp n r+1) := by
  have eq := Finset.mul_prod_erase n.primeFactors (fun r => comp n r+1) (Finset.mem_erase.mp pm).2
  have bal : (∏ r ∈ n.primeFactors, (comp n r+1)) = 2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have odd := Nat.odd_iff.mp (component_data h.2.ne' pm).2
  have twice : comp n p+1 = 2 * halfRow n p := by dsimp only [halfRow]; omega
  rw [bal,twice,Nat.mul_assoc] at eq
  omega

private lemma half_pos {n p : ℕ} (hn : n ≠ 0) (pm : p ∈ oddBases n) :
    1 < halfRow n p := by
  have := (component_data hn pm).1
  dsimp only [halfRow]
  omega

private lemma other_row_dvd {n p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n)
    (rm : r ∈ n.primeFactors) (ne : r ≠ p) : comp n r+1 ∣ n / halfRow n p := by
  let t := ∏ q ∈ n.primeFactors.erase p, (comp n q+1)
  have eq : n = halfRow n p*t := row_product h pm
  have quo : n / halfRow n p = t := by
    calc n / halfRow n p = (halfRow n p*t) / halfRow n p := congrArg (· / halfRow n p) eq
         _ = t := Nat.mul_div_cancel_left _ (by have := half_pos h.2.ne' pm; omega)
  rw [quo]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne,rm⟩)

private lemma half_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n) :
    halfRow n p ∣ n := ⟨_,row_product h pm⟩

private lemma even_fails {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n)
    (many : 1 < (oddBases n).card) (even : 2 ∣ halfRow n p) : p ∈ sharedRows n := by
  obtain ⟨r,rm,ne⟩ := Finset.exists_mem_ne many p
  have odd := (component_data h.2.ne' rm).2
  have d : 2 ∣ comp n r+1 := by obtain ⟨k,hk⟩ := odd; exact ⟨k+1,by omega⟩
  exact Finset.mem_filter.mpr ⟨pm,fun cop => by
    have bad := Nat.eq_one_of_dvd_coprimes cop even
      (d.trans (other_row_dvd h pm (Finset.mem_erase.mp rm).2 ne))
    omega⟩

private lemma whole_power {n x q : ℕ} (hn : n ≠ 0) (xd : x ∣ n)
    (cop : x.Coprime (n/x)) (qm : q ∈ x.primeFactors) :
    x.factorization q = n.factorization q := by
  have eq : x*(n/x)=n := Nat.mul_div_cancel' xd
  have xn : x ≠ 0 := fun z => hn (by simpa [z] using eq.symm)
  have yn : n/x ≠ 0 := fun z => hn (by simpa [z] using eq.symm)
  have qd := Nat.dvd_of_mem_primeFactors qm
  have pr := Nat.prime_of_mem_primeFactors qm
  have nd : ¬ q ∣ n/x := fun dv => pr.ne_one (Nat.eq_one_of_dvd_coprimes cop qd dv)
  have ex := congrArg (fun u : ℕ => u.factorization q) eq
  simpa [Nat.factorization_mul xn yn,Nat.factorization_eq_zero_of_not_dvd nd] using ex

private lemma other_half_dvd_shift {n p : ℕ} (hn : n ≠ 0) (pm : p ∈ oddBases n) :
    halfRow n p ∣ comp n p+1 := by
  obtain ⟨k,eq⟩ := (component_data hn pm).2
  exact ⟨2,by dsimp only [halfRow]; omega⟩

/-- At most twice as many halving-chain starts as rows with a shared factor,
apart from the possible single odd component. -/
theorem component_starts_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (starts (components n)).card ≤ 2*(sharedRows n).card+1 := by
  classical
  let P := oddBases n
  let C := components n
  let D := sharedRows n
  let R := P.filter (fun p => halfRow n p ∉ C)
  have transfer : starts C ⊆ R.image (comp n) := by
    intro x xm
    obtain ⟨cm,miss⟩ := Finset.mem_filter.mp xm
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp cm
    subst x
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨pm,miss⟩,rfl⟩
  have sizeR := (Finset.card_le_card transfer).trans Finset.card_image_le
  by_cases many : 1 < P.card
  · let children := fun p : ℕ => if p ∈ D then (∅ : Finset ℕ) else (halfRow n p).primeFactors
    have hD : D ⊆ P := Finset.filter_subset _ _
    have facts {p : ℕ} (pm : p ∈ P) (clean : p ∉ D) :
        ¬ 2 ∣ halfRow n p ∧ (halfRow n p).Coprime (n / halfRow n p) := by
      exact ⟨fun dv => clean (even_fails h pm many dv),
        Classical.not_not.mp (fun bad => clean (Finset.mem_filter.mpr ⟨pm,bad⟩))⟩
    have childIn {p q : ℕ} (pm : p ∈ P) (qm : q ∈ children p) : q ∈ P := by
      by_cases bad : p ∈ D
      · simp [children,bad] at qm
      · have m : q ∈ (halfRow n p).primeFactors := by simpa only [children,if_neg bad] using qm
        have dv := Nat.dvd_of_mem_primeFactors m
        exact Finset.mem_erase.mpr ⟨fun eq => (facts pm bad).1 (eq ▸ dv),
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors m,dv.trans (half_dvd h pm),h.2.ne'⟩⟩
    have disj : (↑P : Set ℕ).PairwiseDisjoint children := by
      intro p pm r rm ne
      apply Finset.disjoint_left.mpr
      intro q qp qr
      by_cases bp : p ∈ D
      · simp [children,bp] at qp
      by_cases br : r ∈ D
      · simp [children,br] at qr
      simp only [children,if_neg bp] at qp
      simp only [children,if_neg br] at qr
      have clash := Nat.eq_one_of_dvd_coprimes (facts pm bp).2 (Nat.dvd_of_mem_primeFactors qp)
        ((Nat.dvd_of_mem_primeFactors qr).trans ((other_half_dvd_shift h.2.ne' rm).trans
          (other_row_dvd h pm (Finset.mem_erase.mp rm).2 ne.symm)))
      exact (Nat.prime_of_mem_primeFactors qp).ne_one clash
    have budget : (∑ p ∈ P, (children p).card) ≤ P.card := by
      rw [← Finset.card_biUnion disj]
      apply Finset.card_le_card
      intro q qm
      obtain ⟨p,pm,qp⟩ := Finset.mem_biUnion.mp qm
      exact childIn pm qp
    have degree (p) (pm : p ∈ P) (good : p ∉ D) :
        1 ≤ (children p).card ∧ (p ∈ R → 2 ≤ (children p).card) := by
      let v := halfRow n p
      have vp : 1 < v := half_pos h.2.ne' pm
      obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
      have qm : q ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qd,by omega⟩
      have fam : children p = v.primeFactors := by simp only [children,if_neg good,v]
      have cc := Finset.card_pos.mpr (show (children p).Nonempty from ⟨q,fam ▸ qm⟩)
      refine ⟨cc,fun root => ?_⟩
      by_contra! no
      obtain ⟨z,zs⟩ := Finset.card_eq_one.mp (by omega : (children p).card = 1)
      have qz : q=z := by simpa [← fam,zs] using qm
      subst z
      have only : v.primeFactors = {q} := fam ▸ zs
      have eq := Nat.prod_primeFactors_pow_factorization (by omega : v ≠ 0)
      rw [only,Finset.prod_singleton] at eq
      have full := whole_power h.2.ne' (half_dvd h pm) (facts pm good).2 qm
      have mem := childIn pm (fam ▸ qm)
      apply (Finset.mem_filter.mp root).2
      exact Finset.mem_image.mpr ⟨q,mem,by simpa only [comp,← full] using eq.symm⟩
    have point (p : ℕ) (pm : p ∈ P) : 1+(if p ∈ R then 1 else 0) ≤
        (children p).card + 2*(if p ∈ D then 1 else 0) := by
      by_cases bad : p ∈ D
      · split_ifs <;> omega
      · obtain ⟨lo,more⟩ := degree p pm bad
        split_ifs <;> simp_all
    have sum := Finset.sum_le_sum point
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const,smul_eq_mul,mul_one] at sum
    have ri : P.filter (fun p => p ∈ R) = R :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
    have di : P.filter (fun p => p ∈ D) = D :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hD)
    rw [ri,di] at sum
    change P.card + R.card ≤ (∑ p ∈ P, (children p).card)+2*D.card at sum
    change (starts C).card ≤ 2*D.card+1
    omega
  · have := Finset.card_le_card (show R ⊆ P from Finset.filter_subset _ _)
    change (starts C).card ≤ 2*D.card+1
    omega

private lemma inverse_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, unitWeight (comp n p)) = 1/2 := by
  have num := Nat.prod_primeFactors_pow_factorization h.2.ne'
  have den : (∏ p∈n.primeFactors,(comp n p+1))=2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  simp only [unitWeight,Finset.prod_div_distrib]
  have d := congrArg (Nat.cast : ℕ → ℚ) den
  have u := congrArg (Nat.cast : ℕ → ℚ) num
  push_cast at u d
  change (∏ p∈n.primeFactors,((p ^ n.factorization p : ℕ):ℚ)) / _ = _
  push_cast
  rw [←u]
  rw [d]
  have pos : (n:ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  field_simp

private lemma odd_component_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) :
    unitWeight (comp n 2) * (∏ x ∈ components n, unitWeight x) = 1/2 := by
  have inj := (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n).mono (show (↑(oddBases n) : Set ℕ) ⊆ ↑n.primeFactors from Finset.erase_subset _ _)
  rw [show (∏ x ∈ components n,unitWeight x) = ∏ p ∈ oddBases n,unitWeight (comp n p) from Finset.prod_image inj]
  exact (Finset.mul_prod_erase n.primeFactors (fun p => unitWeight (comp n p)) two).trans (inverse_product h)

/-- A bound on the number of shared rows bounds the full binary component. -/
theorem bounded_binary_of_shared_rows (k : ℕ) : ∃ B : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (sharedRows n).card ≤ k → n.factorization 2 ≤ B := by
  obtain ⟨B,cap⟩ := block_bound (2*k+2) 2
  refine ⟨B,?_⟩
  intro n h hk
  by_cases two : 2 ∈ n.primeFactors
  · have prop (x) (xm : x ∈ components n) : 2 < x ∧ Odd x := by
      obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp xm
      exact component_data h.2.ne' pm
    obtain ⟨L,len,good,prod⟩ := chain_partition (components n) prop
      (fun _ hm _ hn ne => component_separated hm hn ne)
    let w := single (comp n 2)
    have wg : w.Good := single_good (pow_pos (by decide) _)
    have whole : ((w::L).map Block.weight).prod = (1:ℚ)/2 := by
      simp only [List.map_cons,List.prod_cons,prod]
      simpa only [w,single,Block.weight,unitWeight,Nat.cast_add,Nat.cast_one] using odd_component_product h two
    have bound := component_starts_le h
    have le := cap (w::L) 1 2 (by simp only [List.length_cons]; omega)
      (by decide) (by decide) (by decide) (by decide)
      (fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ wg) (good z))
      whole w (by simp)
    change comp n 2 ≤ B at le
    exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans le
  · have nd : ¬2 ∣ n := fun dv => two (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,h.2.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd]
    omega

private lemma odd_card_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (oddBases n).card ≤ n.factorization 2 + 1 := by
  have dv : 2^(oddBases n).card ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq h,← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p pm => by
      obtain ⟨t,eq⟩ := (component_data h.2.ne' pm).2
      exact ⟨t+1,by change 1+comp n p=_; omega⟩)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset ..))
  have le := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) h.2.ne')).mp dv
  rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization] at le
  simpa [add_comm] using le

/-- Finitely many unitary perfect numbers have at most k odd half-shifts
sharing a prime with the complementary factor of n. -/
theorem finite_of_shared_rows (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ((n.primeFactors.erase 2).filter
      (fun p => let v := (p^n.factorization p+1)/2
                ¬v.Coprime (n/v))).card ≤ k}.Finite := by
  obtain ⟨B,ub⟩ := bounded_binary_of_shared_rows k
  apply (OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (B+2)).subset
  rintro n ⟨h,hk⟩
  refine ⟨h,?_⟩
  have c := odd_card_bound h
  have b := ub h hk
  have small : n.primeFactors.card ≤ (n.primeFactors.erase 2).card+1 := by
    by_cases m : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_add_one m]
    · simp [Finset.erase_eq_of_notMem m]
  change n.primeFactors.card ≤ B+2
  change (n.primeFactors.erase 2).card ≤ n.factorization 2+1 at c
  omega

theorem finite_iff_uniform_shared_rows : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃ k : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (sharedRows n).card ≤ k := by
  constructor
  · intro fin
    obtain ⟨k,cap⟩ := (fin.image (fun n => (sharedRows n).card)).bddAbove
    exact ⟨k,fun n h => cap ⟨n,h,rfl⟩⟩
  · rintro ⟨k,cap⟩
    exact (finite_of_shared_rows k).subset (fun n h => ⟨h,cap n h⟩)

private def reserve (x : ℕ) : ℚ := ((x:ℚ)-1)/x
private def endpointWeight (x : ℕ) : ℚ := ((x:ℚ)-1)/(x+1)

private lemma one_child {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (pm : p ∈ oddBases n) (clean : p ∉ sharedRows n) :
    ∃ q ∈ oddBases n, q ∣ halfRow n p ∧ comp n q ∣ halfRow n p := by
  have pos := half_pos h.2.ne' pm
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : halfRow n p ≠ 1)
  have q2 : q ≠ 2 := fun eq => clean (even_fails h pm many (eq ▸ dv))
  have m := Nat.mem_primeFactors.mpr ⟨pr,dv,(show halfRow n p ≠ 0 by omega)⟩
  have cp : (halfRow n p).Coprime (n / halfRow n p) :=
    Classical.not_not.mp (fun b => clean (Finset.mem_filter.mpr ⟨pm,b⟩))
  have eq := whole_power h.2.ne' (half_dvd h pm) cp m
  refine ⟨q,Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨pr,dv.trans (half_dvd h pm),h.2.ne'⟩⟩,dv,?_⟩
  change q ^ n.factorization q ∣ _
  rw [←eq]
  exact Nat.ordProj_dvd ..

/-- If 3 is a full component, 9 is excluded. The resulting gap on edges into
5 allows improved weights at 5 and then at 3. -/
private def potential (n x : ℕ) : ℚ :=
  if 3 ∈ components n ∧ x=3 then 3/4 else
    if 3 ∈ components n ∧ x=5 then 9/10 else reserve x

private lemma potential_ge (n x : ℕ) : reserve x ≤ potential n x := by
  unfold potential
  split_ifs with u v
  · rw [u.2]; norm_num [reserve]
  · rw [v.2]; norm_num [reserve]
  · rfl

private lemma potential_le_one (n x : ℕ) (hx : 2 < x) : potential n x ≤ 1 := by
  unfold potential
  split_ifs
  · norm_num
  · norm_num
  · have z : (2:ℚ) < x := by exact_mod_cast hx
    dsimp [reserve]; apply (div_le_one (by linarith)).mpr; linarith

private lemma edge_gain {n x y : ℕ} (xm : x ∈ components n) (xx : 2 < x) (yy : 2 < y)
    (div : y ∣ (x+1)/2) (odd : Odd x) :
    potential n y ≤ unitWeight x * potential n x := by
  have hpos : 0 < (x+1)/2 := by omega
  have ly := Nat.le_of_dvd hpos div
  have lq : 2*(y:ℚ) ≤ (x:ℚ)+1 := by exact_mod_cast (show 2*y ≤ x+1 by omega)
  have xr : (2:ℚ) < x := by exact_mod_cast xx
  have yr : (2:ℚ) < y := by exact_mod_cast yy
  have wp : 0 ≤ unitWeight x := by unfold unitWeight; positivity
  have id : unitWeight x * reserve x = endpointWeight x := by
    dsimp [unitWeight,reserve,endpointWeight]; field_simp
  have base : endpointWeight x ≤ unitWeight x * potential n x :=
    id ▸ mul_le_mul_of_nonneg_left (potential_ge n x) wp
  by_cases three : 3 ∈ components n
  · by_cases y3 : y=3
    · subst y
      by_cases x5 : x=5
      · subst x; norm_num [unitWeight,potential, three]
      · have ox := Nat.odd_iff.mp odd
        have large : 7 ≤ x := by omega
        rw [show potential n 3=3/4 by simp [potential,three]]
        apply le_trans _ base
        dsimp [endpointWeight]
        apply (le_div_iff₀ (by linarith)).mpr
        have : (7:ℚ) ≤ x := by exact_mod_cast large
        linarith
    · by_cases y5 : y=5
      · subst y
        have n9 : x ≠ 9 := by
          rintro rfl
          have bad := component_separated three xm (by decide : 3 ≠ 9)
          norm_num [Nat.Coprime] at bad
        have ox := Nat.odd_iff.mp odd
        obtain ⟨j,je⟩ := div
        have large : 19 ≤ x := by omega
        rw [show potential n 5=9/10 by norm_num [potential,three]]
        apply le_trans _ base
        dsimp [endpointWeight]
        apply (le_div_iff₀ (by linarith)).mpr
        have : (19:ℚ) ≤ x := by exact_mod_cast large
        linarith
      · rw [show potential n y = reserve y by simp [potential,y3,y5]]
        apply le_trans _ base
        dsimp [reserve,endpointWeight]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith only [lq]
  · rw [show potential n y = reserve y by simp [potential,three]]
    apply le_trans _ base
    dsimp [reserve,endpointWeight]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [lq]

/-- At every component cutoff the product of inverse abundancies is bounded
below by the product of endpoint weights on shared rows. The endpoint weight
is at least (x-1)/(x+1), with improvements at 3 and 5 when 3 is a full component. -/
theorem shared_product_at_cutoff {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (X : ℕ) :
    let S := (oddBases n).filter (fun p => comp n p ≤ X)
    (∏ p ∈ S.filter (fun p => p ∈ sharedRows n), (unitWeight (comp n p) * potential n (comp n p))) ≤
      ∏ p ∈ S, unitWeight (comp n p) := by
  classical
  let S := (oddBases n).filter (fun p => comp n p ≤ X)
  let D := S.filter (fun p => p ∈ sharedRows n)
  let G := S.filter (fun p => p ∉ sharedRows n)
  let t := fun p => potential n (comp n p)
  let w := fun p => unitWeight (comp n p)
  let d := fun p => w p*t p
  change (∏ p∈D,d p) ≤ ∏p∈S,w p
  have child (p) (pm : p ∈ G) : ∃ q ∈ S, q ∣ halfRow n p ∧ comp n q ∣ halfRow n p := by
    obtain ⟨sm,clean⟩ := Finset.mem_filter.mp pm
    obtain ⟨om,small⟩ := Finset.mem_filter.mp sm
    obtain ⟨q,qm,dv,le⟩ := one_child h many om clean
    have := (component_data h.2.ne' om).1
    have sz : halfRow n p ≤ comp n p := by dsimp only [halfRow]; omega
    exact ⟨q,Finset.mem_filter.mpr ⟨qm,(Nat.le_of_dvd (by have := half_pos h.2.ne' om; omega) le).trans (sz.trans small)⟩,dv,le⟩
  choose! f mem dvd le using child
  have inj : Set.InjOn f ↑G := by
    intro p pm r rm eq
    by_contra ne
    obtain ⟨sm,clean⟩ := Finset.mem_filter.mp pm
    have om := (Finset.mem_filter.mp sm).1
    have orm := (Finset.mem_filter.mp (Finset.mem_filter.mp rm).1).1
    have cp : (halfRow n p).Coprime (n / halfRow n p) :=
      Classical.not_not.mp (fun b => clean (Finset.mem_filter.mpr ⟨om,b⟩))
    have dv : f p ∣ halfRow n r := eq ▸ dvd r rm
    have one := Nat.eq_one_of_dvd_coprimes cp (dvd p pm) (dv.trans
      ((other_half_dvd_shift h.2.ne' orm).trans (other_row_dvd h om (Finset.mem_erase.mp orm).2 (Ne.symm ne))))
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp (mem p pm)).1).2).ne_one one
  have pos (p) (m : p ∈ S) : (2:ℚ) < comp n p := by
    exact_mod_cast (component_data h.2.ne' (Finset.mem_filter.mp m).1).1
  have tp (p) (m : p ∈ S) : 0 < t p := by
    have z := pos p m
    exact lt_of_lt_of_le (show 0 < reserve (comp n p) by dsimp only [reserve]; apply div_pos <;> linarith) (potential_ge ..)
  have t1 (p) (m : p ∈ S) : t p ≤ 1 :=
    potential_le_one _ _ (component_data h.2.ne' (Finset.mem_filter.mp m).1).1
  have dp (p) (m : p ∈ S) : 0 ≤ d p := by
    exact mul_nonneg (by dsimp only [w,unitWeight]; positivity) (tp p m).le
  have less (p) (m : p ∈ G) : t (f p) ≤ d p := by
    have om := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    have fm := (Finset.mem_filter.mp (mem p m)).1
    exact edge_gain (Finset.mem_image_of_mem _ om) (component_data h.2.ne' om).1
      (component_data h.2.ne' fm).1 (le p m) (component_data h.2.ne' om).2
  have sub : G.image f ⊆ S := by
    intro q qm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp qm; exact mem p pm
  have bound : (∏p∈S,t p) ≤ ∏p∈G,d p := calc
    _ ≤ ∏p∈G.image f,t p := Finset.prod_le_prod_of_subset_of_le_one sub
      (fun p m => (tp p m).le) (fun p m _ => t1 p m)
    _ = ∏p∈G,t (f p) := Finset.prod_image inj
    _ ≤ _ := Finset.prod_le_prod (fun p m => (tp _ (mem p m)).le) less
  have all : (∏p∈D,d p)*(∏p∈G,d p) = (∏p∈S,w p)*(∏p∈S,t p) := calc
    _ = ∏p∈S,d p := Finset.prod_filter_mul_prod_filter_not .. 
    _ = _ := by rw [← Finset.prod_mul_distrib]
  exact le_of_mul_le_mul_right (a:=(∏p∈S,t p))
    ((mul_le_mul_of_nonneg_left bound (Finset.prod_nonneg (fun p m => dp p (Finset.mem_filter.mp m).1))).trans_eq all)
    (Finset.prod_pos tp)

private lemma product_loss (S : Finset ℕ) (c : ℕ → ℕ) (pos : ∀ p∈S, 2 < c p) :
    1-2*(∑p∈S,1/((c p:ℚ)+1)) ≤ ∏p∈S,endpointWeight (c p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S miss ih =>
    rw [Finset.sum_insert miss,Finset.prod_insert miss]
    have z : (2:ℚ) < c p := by exact_mod_cast pos p (Finset.mem_insert_self ..)
    have non : 0 ≤ endpointWeight (c p) := by
      dsimp [endpointWeight]; apply div_nonneg <;> linarith
    have est := mul_le_mul_of_nonneg_left (ih (fun q m => pos q (Finset.mem_insert_of_mem m))) non
    have eq : endpointWeight (c p)=1-2/((c p:ℚ)+1) := by
      dsimp [endpointWeight]; field_simp; ring
    have nn : 0 ≤ (∑q∈S,1/((c q:ℚ)+1)) := Finset.sum_nonneg (fun _ _ => by positivity)
    have pw : 0 ≤ (1/((c p:ℚ)+1))*(∑q∈S,1/((c q:ℚ)+1)) := mul_nonneg (by positivity) nn
    apply le_trans _ est
    rw [eq]
    rw [show 2/((c p:ℚ)+1)=2*(1/((c p:ℚ)+1)) by ring]
    nlinarith only [pw]

private lemma control_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (m : 3 ∈ oddBases n) :
    (9:ℚ)/16 ≤ unitWeight (comp n 3)*potential n (comp n 3) := by
  let x := comp n 3
  have big : 2 < x := (component_data h.2.ne' m).1
  have odd := Nat.odd_iff.mp (component_data h.2.ne' m).2
  change (9:ℚ)/16 ≤ unitWeight x * potential n x
  by_cases eq : x=3
  · have mem : 3 ∈ components n := eq ▸ Finset.mem_image_of_mem (comp n) m
    rw [eq]; norm_num [unitWeight,potential,mem]
  · have xl : 5 ≤ x := by change x % 2 = 1 at odd; omega
    have xr : (5:ℚ) ≤ x := by exact_mod_cast xl
    have z : (9:ℚ)/16 ≤ endpointWeight x := by
      dsimp [endpointWeight]
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    apply z.trans
    calc endpointWeight x = unitWeight x * reserve x := by
           dsimp [unitWeight,reserve,endpointWeight]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (potential_ge n x) (by unfold unitWeight; positivity)

private lemma factor_three_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) :
    (9:ℚ)/16*(∏p∈(sharedRows n).erase 3,endpointWeight (comp n p)) ≤
      ∏x∈components n,unitWeight x := by
  classical
  let P := oddBases n
  let D := sharedRows n
  let w := fun p => unitWeight (comp n p)*potential n (comp n p)
  let d := fun p => endpointWeight (comp n p)
  have all := shared_product_at_cutoff h many n
  have cut : P.filter (fun p => comp n p ≤ n)=P :=
    Finset.filter_true_of_mem fun p _ => Nat.le_of_dvd h.2 (Nat.ordProj_dvd n p)
  change (∏ p ∈ (P.filter (fun p => comp n p ≤ n)).filter (fun p => p ∈ D), w p) ≤
    ∏p∈P.filter (fun p => comp n p ≤ n),unitWeight (comp n p) at all
  have inter : P.filter (fun p => p ∈ D)=D :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
  rw [cut,inter] at all
  have inj := (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n).mono (show (↑P : Set ℕ) ⊆ ↑n.primeFactors from Finset.erase_subset _ _)
  rw [show (∏x∈components n,unitWeight x)=∏p∈P,unitWeight (comp n p) from Finset.prod_image inj]
  apply le_trans _ all
  have pos (p) (m : p ∈ D) : (2:ℚ) < comp n p := by
    exact_mod_cast (component_data h.2.ne' (Finset.mem_filter.mp m).1).1
  have dn (p) (m : p∈D) : 0 ≤ d p := by
    have z := pos p m; dsimp only [d,endpointWeight]; exact div_nonneg (by linarith) (by linarith)
  have le (p) (m : p∈D) : d p ≤ w p := by
    have z := pos p m
    change endpointWeight (comp n p) ≤ unitWeight (comp n p)*potential n (comp n p)
    calc _ = unitWeight (comp n p)*reserve (comp n p) := by dsimp [unitWeight,reserve,endpointWeight]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (potential_ge ..) (by dsimp [unitWeight]; positivity)
  change (9:ℚ)/16*(∏p∈D.erase 3,d p) ≤ ∏p∈D,w p
  by_cases three : 3 ∈ D
  · rw [← Finset.mul_prod_erase D w three]
    exact mul_le_mul (control_three h (Finset.mem_filter.mp three).1)
      (Finset.prod_le_prod (fun p m => dn p (Finset.mem_of_mem_erase m)) (fun p m => le p (Finset.mem_of_mem_erase m)))
      (Finset.prod_nonneg (fun p m => dn p (Finset.mem_of_mem_erase m)))
      ((by norm_num : (0:ℚ) ≤ 9/16).trans (control_three h (Finset.mem_filter.mp three).1))
  · rw [Finset.erase_eq_of_notMem three]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg dn) (by norm_num)).trans (Finset.prod_le_prod dn le)

private lemma two_odd_components {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2 ≤ n.factorization 2) :
    2 ∈ n.primeFactors ∧ 1 < (oddBases n).card := by
  classical
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.prime_two.dvd_iff_one_le_factorization h.2.ne' |>.mpr (by omega),h.2.ne'⟩
  refine ⟨two,?_⟩
  by_contra! few
  have lim : (components n).card ≤ 1 := Finset.card_image_le.trans few
  have oddlower : (3:ℚ)/4 ≤ ∏x∈components n,unitWeight x := by
    by_cases empty : components n = ∅
    · rw [empty,Finset.prod_empty]; norm_num
    · have ne := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (by omega : (components n).card=1)
      have m : x ∈ components n := eq ▸ Finset.mem_singleton_self _
      obtain ⟨p,pm,px⟩ := Finset.mem_image.mp m
      have big : 2 < x := px ▸ (component_data h.2.ne' pm).1
      have z : (3:ℚ) ≤ x := by exact_mod_cast big
      rw [eq,Finset.prod_singleton]
      dsimp [unitWeight]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have y : 4 ≤ comp n 2 := by simpa [comp] using Nat.pow_le_pow_right (by decide : 0<2) ha
  have yr : (4:ℚ) ≤ comp n 2 := by exact_mod_cast y
  have binary : (4:ℚ)/5 ≤ unitWeight (comp n 2) := by
    dsimp [unitWeight]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have le := mul_le_mul binary oddlower (by norm_num : (0:ℚ)≤3/4) ((by norm_num : (0:ℚ)≤4/5).trans binary)
  rw [odd_component_product h two] at le; norm_num at le

/-- Shared odd rows outside the base 3 retain a positive, explicit mass
at all binary exponents a ≥ 4. The lower bound approaches 1/18. -/
theorem mass_shared_away_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2 ≤ n.factorization 2) :
    (1-8/(2:ℚ)^n.factorization 2)/18 ≤ ∑p∈(sharedRows n).erase 3,1/((comp n p:ℚ)+1) := by
  obtain ⟨two,many⟩ := two_odd_components h ha
  have loss := product_loss ((sharedRows n).erase 3) (comp n) (fun p pm =>
    (component_data h.2.ne' (Finset.mem_filter.mp (Finset.mem_of_mem_erase pm)).1).1)
  have bound := (mul_le_mul_of_nonneg_left loss (by norm_num : (0:ℚ)≤9/16)).trans (factor_three_bound h many)
  have eq := odd_component_product h two
  have powpos : (0:ℚ) < (2:ℚ)^n.factorization 2 := by positivity
  have val : (∏x∈components n,unitWeight x) = ((2:ℚ)^n.factorization 2+1)/(2*(2:ℚ)^n.factorization 2) := by
    dsimp only [unitWeight,comp] at eq ⊢
    push_cast at eq
    field_simp at eq ⊢
    linarith
  rw [val] at bound
  have expr : ((2:ℚ)^n.factorization 2+1)/(2*(2:ℚ)^n.factorization 2)
              = (1+1/(2:ℚ)^n.factorization 2)/2 := by field_simp
  rw [expr] at bound
  rw [show 8/(2:ℚ)^n.factorization 2 = 8*(1/(2:ℚ)^n.factorization 2) by ring]
  linarith only [bound]

/-- When the binary exponent is at least four, rows away from 3 alone
carry at least 1/36 in reciprocal shifted component weight. -/
theorem mass_of_sixteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2) :
    (1:ℚ)/36 ≤ ∑p∈(sharedRows n).erase 3,1/((comp n p:ℚ)+1) := by
  have pow : (16:ℚ) ≤ 2^n.factorization 2 := calc
    (16:ℚ) = 2^4 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have lim : (8:ℚ) / 2^n.factorization 2 ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply le_trans _ (mass_shared_away_three h (by omega))
  linarith only [lim]

/-- A full prime power away from 3 witnesses sharing at a scale linear
in the number of shared odd rows away from 3. -/
theorem small_shared_away_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2) :
    ∃ p ∈ (sharedRows n).erase 3, comp n p + 1 ≤ 36*((sharedRows n).erase 3).card := by
  classical
  let S := (sharedRows n).erase 3
  change ∃ p ∈ S, comp n p + 1 ≤ 36*S.card
  by_contra! no
  have bound (p) (pm : p ∈ S) : 1/((comp n p:ℚ)+1) ≤ 1/(36*(S.card:ℚ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_of_lt (no p pm)
  have le := Finset.sum_le_sum bound
  have eql : (∑ _p∈S,1/(36*(S.card:ℚ)+1)) = (S.card:ℚ)/(36*(S.card:ℚ)+1) := by simp [div_eq_mul_inv]
  rw [eql] at le
  have lt : (S.card:ℚ)/(36*(S.card:ℚ)+1) < 1/36 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact (not_lt_of_ge (mass_of_sixteen h ha)) (le.trans_lt lt)

private abbrev omegaCount := ArithmeticFunction.cardFactors

/-- The total number of prime factors of 2n, counted with multiplicity, in
excess of two for each odd prime divisor of n. -/
private abbrev excess (n : ℕ) : ℕ := omegaCount (2*n) - 2*(oddBases n).card

private lemma omega_prod (S : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ i∈S, f i ≠ 0) :
    omegaCount (∏ i∈S,f i) = ∑ i∈S,omegaCount (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [omegaCount]
  | insert p S miss ih =>
    have pn := nz p (Finset.mem_insert_self ..)
    have sn := fun i m => nz i (Finset.mem_insert_of_mem m)
    rw [Finset.prod_insert miss,Finset.sum_insert miss,ArithmeticFunction.cardFactors_mul pn
      (Finset.prod_ne_zero_iff.mpr sn),ih sn]

private lemma odd_part_omega {n : ℕ} (hn : n ≠ 0) :
    omegaCount (2*n) = 1 + n.factorization 2 + ∑p∈oddBases n,n.factorization p := by
  have prod := omega_prod n.primeFactors (comp n) (fun p m => pow_ne_zero _ (Nat.prime_of_mem_primeFactors m).ne_zero)
  rw [OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn (n:=n)] at prod
  have pw : (∑ p ∈ n.primeFactors,omegaCount (comp n p)) = ∑p∈n.primeFactors,n.factorization p :=
    Finset.sum_congr rfl (fun p m => ArithmeticFunction.cardFactors_apply_prime_pow (Nat.prime_of_mem_primeFactors m))
  rw [ArithmeticFunction.cardFactors_mul (by decide) hn,ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,prod,pw]
  by_cases two : 2 ∈ n.primeFactors
  · have split := Finset.add_sum_erase n.primeFactors (fun p => n.factorization p) two
    dsimp only [oddBases]; omega
  · have nd : ¬2 ∣ n := fun dv => two (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,hn⟩)
    simp [oddBases,Finset.erase_eq_of_notMem two,Nat.factorization_eq_zero_of_not_dvd nd]

private lemma repeated_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ((oddBases n).filter (fun p => 2 ≤ n.factorization p)).card ≤ excess n := by
  let P := oddBases n
  have point (p) (pm : p ∈ P) :
      1+(if 2 ≤ n.factorization p then 1 else 0) ≤ n.factorization p := by
    have m := (Finset.mem_erase.mp pm).2
    have := (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors m)
    split_ifs <;> omega
  have count := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole] at count
  change P.card + (P.filter (fun p => 2 ≤ n.factorization p)).card ≤ ∑p∈P,n.factorization p at count
  have charge : P.card ≤ n.factorization 2+1 := odd_card_bound h
  rw [excess,odd_part_omega h.2.ne']
  apply Nat.le_sub_of_add_le
  change (P.filter (fun p => 2 ≤ n.factorization p)).card + 2*P.card ≤
    1 + n.factorization 2 + ∑p∈P,n.factorization p
  omega

private lemma large_shift_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ((oddBases n).filter (fun p => ¬ (halfRow n p).Prime)).card ≤ excess n := by
  let P := oddBases n
  have point (p) (pm : p ∈ P) :
      2+(if ¬ (halfRow n p).Prime then 1 else 0) ≤ omegaCount (comp n p+1) := by
    have pos := half_pos h.2.ne' pm
    have twice : comp n p+1=2*halfRow n p := by
      have odd := Nat.odd_iff.mp (component_data h.2.ne' pm).2
      dsimp only [halfRow]; omega
    have op : 0 < omegaCount (halfRow n p) := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr pos
    rw [twice,ArithmeticFunction.cardFactors_mul (by decide) (by omega),ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
    by_cases pr : (halfRow n p).Prime
    · simp [pr]
    · have no : omegaCount (halfRow n p) ≠ 1 := fun eq => pr (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp eq)
      simp only [pr,not_false_eq_true,if_true]
      dsimp only [omegaCount] at op no
      omega
  have c := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_boole] at c
  have sub : (∑p∈P,omegaCount (comp n p+1)) ≤ ∑p∈n.primeFactors,omegaCount (comp n p+1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun _ _ _ => Nat.zero_le _)
  have total := omega_prod n.primeFactors (fun p => comp n p+1) (fun p _ => Nat.succ_ne_zero _)
  have bal : (∏p∈n.primeFactors,(comp n p+1))=2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  rw [bal] at total
  change (P.filter (fun p => ¬ (halfRow n p).Prime)).card ≤ omegaCount (2*n)-2*P.card
  rw [total]
  apply Nat.le_sub_of_add_le
  change P.card*2 + (P.filter (fun p => ¬ (halfRow n p).Prime)).card ≤ ∑p∈P,omegaCount (comp n p+1) at c
  simpa only [Nat.mul_comm 2, Nat.add_comm _ (P.card * 2)] using c.trans sub

private lemma half_injective {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    Set.InjOn (halfRow n) ↑(oddBases n) := by
  intro p pm q qm eq
  apply OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n (Finset.mem_erase.mp pm).2 (Finset.mem_erase.mp qm).2
  have po := Nat.odd_iff.mp (component_data h.2.ne' pm).2
  have qo := Nat.odd_iff.mp (component_data h.2.ne' qm).2
  dsimp only [halfRow] at eq
  change comp n p = comp n q
  omega

theorem shared_rows_le_excess {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (sharedRows n).card ≤ 2*excess n+1 := by
  classical
  let D := sharedRows n
  let R := (oddBases n).filter (fun p => 2 ≤ n.factorization p)
  let Q := D.filter (fun p => (halfRow n p).Prime)
  have carry : Q.image (halfRow n) ⊆ insert 2 R := by
    intro q qm
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp qm
    obtain ⟨dm,pr⟩ := Finset.mem_filter.mp pm
    obtain ⟨om,fail⟩ := Finset.mem_filter.mp dm
    subst q
    let x := halfRow n p
    by_cases two : x=2
    · exact two ▸ Finset.mem_insert_self .. 
    · have dv : x ∣ n := half_dvd h om
      have extra : x ∣ n/x := by
        by_contra notdiv
        exact fail (pr.coprime_iff_not_dvd.mpr notdiv)
      have sq : x^2 ∣ n := by
        rw [← Nat.mul_div_cancel' dv,pow_two]
        exact Nat.mul_dvd_mul_left _ extra
      have exp := (pr.pow_dvd_iff_le_factorization h.2.ne').mp sq
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨two,Nat.mem_primeFactors.mpr ⟨pr,dv,h.2.ne'⟩⟩,exp⟩)
  have inj := (half_injective h).mono (show (↑Q : Set ℕ) ⊆ ↑(oddBases n) from
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have cq : Q.card ≤ R.card+1 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_card carry).trans (Finset.card_insert_le ..)
  have neg : D.filter (fun p => ¬ (halfRow n p).Prime) ⊆
      (oddBases n).filter (fun p => ¬ (halfRow n p).Prime) := by
    intro p m
    obtain ⟨dm,np⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp dm).1,np⟩
  have cn := (Finset.card_le_card neg).trans (large_shift_count h)
  have parts : Q.card+(D.filter (fun p => ¬ (halfRow n p).Prime)).card = D.card :=
    Finset.card_filter_add_card_filter_not .. 
  have rr : R.card ≤ excess n := repeated_count h
  change D.card ≤ _
  omega

/-- Bounded excess Ω(2n)−2ω(odd part of n) alone implies finiteness. -/
theorem finite_of_bounded_excess (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      ArithmeticFunction.cardFactors (2*n) - 2*(n.primeFactors.erase 2).card ≤ k}.Finite := by
  apply (finite_of_shared_rows (2*k+1)).subset
  rintro n ⟨h,hk⟩
  change excess n ≤ k at hk
  exact ⟨h,(shared_rows_le_excess h).trans (by omega)⟩

/-- Bound the odd components with an additional factor of two in their shifts. -/
def H1 : Prop := ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ n.primeFactors.card → 4 ≤ n.factorization 2 →
  ((n.primeFactors.erase 2).filter (fun p => 4 ∣ p^n.factorization p+1)).card ≤ k

/-- Bound components having an odd half-shift that shares a prime with
the complementary factor of n. -/
def H2 : Prop := ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ n.primeFactors.card → 4 ≤ n.factorization 2 →
  ((n.primeFactors.erase 2).filter (fun p =>
    ¬ 4 ∣ p^n.factorization p+1 ∧
    ¬ ((p^n.factorization p+1)/2).Coprime (n/((p^n.factorization p+1)/2)))).card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H2 := by
  rintro ⟨j,one⟩ ⟨k,two⟩
  obtain ⟨B,bound⟩ := bounded_binary_of_shared_rows (j+k)
  refine ⟨max B 3,fun n h many => ?_⟩
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases high : 4 ≤ n.factorization 2
  · apply le_trans _ (le_max_left B 3)
    apply bound h
    let A := (oddBases n).filter (fun p => 4 ∣ comp n p+1)
    let C := (oddBases n).filter (fun p => ¬4 ∣ comp n p+1 ∧ ¬(halfRow n p).Coprime (n/halfRow n p))
    have sub : sharedRows n ⊆ A∪C := by
      intro p m
      obtain ⟨pm,shared⟩ := Finset.mem_filter.mp m
      by_cases four : 4 ∣ comp n p+1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,four⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,four,shared⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add (one n h many high) (two n h many high)))
  · omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R3

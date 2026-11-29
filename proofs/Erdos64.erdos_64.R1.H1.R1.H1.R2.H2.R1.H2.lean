import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1

namespace E64v

theorem alt_ne {Γ : Type*} [Group Γ] (a b : Γ) (haa : a*a = 1) (hbb : b*b = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (i j : ℕ) : (a*b)^i * a ≠ (a*b)^j := by
  intro e
  have ea : a = ((a*b)^i)⁻¹ * (a*b)^j := by rw [← e, inv_mul_cancel_left]
  have hcomm : Commute (a*b) (((a*b)^i)⁻¹ * (a*b)^j) :=
    ((Commute.refl (a*b)).pow_right i).inv_right.mul_right ((Commute.refl (a*b)).pow_right j)
  rw [← ea] at hcomm
  have h1 : a*b*a = b := by rw [hcomm.eq, ← mul_assoc, haa, one_mul]
  have hsq : (a*b)*(a*b) = 1 := by rw [← mul_assoc, h1, hbb]
  have pows : ∀ n : ℕ, (a*b)^n = 1 ∨ (a*b)^n = a*b := by
    intro n
    induction n with
    | zero => left; exact pow_zero _
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h
      · right; rw [h, one_mul]
      · left; rw [h, hsq]
  rcases pows i with hi | hi <;> rcases pows j with hj | hj <;> rw [hi, hj] at e <;>
    first
      | exact ha1 (by simpa using e)
      | exact hb1 (by simpa using e)
      | (rw [h1] at e; first | exact hb1 e | exact ha1 (by simpa using e))

theorem three_inv {Γ : Type*} [Group Γ] [Finite Γ] (a b c : Γ) (haa : a*a = 1) (hbb : b*b = 1)
    (h : ℕ) (hh : 2 ≤ h) (hcard : Nat.card Γ = 2*(2*h)) (oab : orderOf (a*b) = 2*h)
    (oac : orderOf (a*c) = 2*h) (obc : orderOf (b*c) = 2*h) : False := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right haa
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have hidx : (Subgroup.zpowers (a*b)).index = 2 := by
    have hm := (Subgroup.zpowers (a*b)).index_mul_card
    rw [Nat.card_zpowers, oab, hcard] at hm
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2*h) hm
  have hsemi : SemiconjBy a (a*b) (a*b)⁻¹ := by
    show a * (a*b) = (a*b)⁻¹ * a
    rw [mul_inv_rev, hai, hbi, ← mul_assoc, haa, one_mul, mul_assoc, haa, mul_one]
  have hpow : ∀ g ∈ Subgroup.zpowers (a*b), ∃ k : ℕ, (a*b)^k = g := fun g hg =>
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hg)
  have small : ∀ g : Γ, orderOf g = 2*h → g*g ≠ 1 := by
    intro g og e
    have d := orderOf_dvd_of_pow_eq_one (show g^2 = 1 by rw [pow_two]; exact e)
    rw [og] at d
    have := Nat.le_of_dvd (by norm_num) d
    omega
  have half : ∀ (g : Γ) (k : ℕ), orderOf g = 2*h → g ≠ (a*b)^(2*k) := by
    intro g k og e
    have hg : g^h = 1 := by
      rw [e, ← pow_mul, show 2*k*h = (2*h)*k by ring, ← oab, pow_mul, pow_orderOf_eq_one, one_pow]
    have d := orderOf_dvd_of_pow_eq_one hg
    rw [og] at d
    have := Nat.le_of_dvd (by omega) d
    omega
  have notH : ∀ g : Γ, g * (a*b) = (a*b)⁻¹ * g → g ∉ Subgroup.zpowers (a*b) := by
    intro g hg hmem
    obtain ⟨k, rfl⟩ := hpow g hmem
    have hc := ((Commute.refl (a*b)).pow_right k).eq
    rw [← hc] at hg
    exact small (a*b) oab (eq_inv_iff_mul_eq_one.1 (mul_right_cancel hg))
  have haH : a ∉ Subgroup.zpowers (a*b) := notH a hsemi.eq
  have hxH : a*b ∈ Subgroup.zpowers (a*b) := Subgroup.mem_zpowers _
  have hbH : b ∉ Subgroup.zpowers (a*b) := fun hb =>
    haH (((Subgroup.mul_mem_iff_of_index_two hidx).1 hxH).2 hb)
  by_cases hcH : c ∈ Subgroup.zpowers (a*b)
  · obtain ⟨k, hk⟩ := hpow c hcH
    have s := (hsemi.pow_right k).eq
    have e : a * c * (a * c) = 1 := by
      rw [← hk]
      calc a * (a*b)^k * (a * (a*b)^k) = a * (a*b)^k * ((a*b)⁻¹^k * a) := by rw [← s]
        _ = a * ((a*b)^k * (a*b)⁻¹^k) * a := by simp only [mul_assoc]
        _ = 1 := by rw [inv_pow, mul_inv_cancel, mul_one, haa]
    exact small (a*c) oac e
  · have hz : b*c ∈ Subgroup.zpowers (a*b) :=
      (Subgroup.mul_mem_iff_of_index_two hidx).2 (iff_of_false hbH hcH)
    obtain ⟨k, hk⟩ := hpow _ hz
    have hy : a*c = (a*b)^(k+1) := by
      rw [pow_succ', hk, mul_assoc, ← mul_assoc b b c, hbb, one_mul]
    rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
    · exact half (b*c) u obc hk.symm
    · exact half (a*c) (u+1) oac (by rw [hy, show 2*u+1+1 = 2*(u+1) by ring])

open SimpleGraph

theorem cyc_copy {V : Type*} (G : SimpleGraph V) (n : ℕ) (hn : 3 ≤ n) (f : ℕ → V)
    (adj : ∀ i, i < n → G.Adj (f i) (f (i+1))) (per : f n = f 0)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : SimpleGraph.cycleGraph n ⊑ G := by
  let : NeZero n := ⟨by omega⟩
  have pos : 1 < n := by omega
  have next (i : Fin n) : G.Adj (f i.val) (f (i+1 : Fin n).val) := by
    have val : (i+1 : Fin n).val = (i.val+1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    have h := adj i.val i.isLt
    by_cases inside : i.val+1 < n
    · rw [val, Nat.mod_eq_of_lt inside]; exact h
    · have e : i.val + 1 = n := by omega
      rw [e, per] at h
      rw [val, e, Nat.mod_self]; exact h
  have adj2 {i j : Fin n} (h : (SimpleGraph.cycleGraph n).Adj i j) : G.Adj (f i.val) (f j.val) := by
    have diff : i-j=1 ∨ j-i=1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using SimpleGraph.cycleGraph_adj'.mp h
    rcases diff with e | e
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
      simpa only [eq] using (next j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
      simpa only [eq] using next i
  exact ⟨⟨⟨fun i => f i.val, fun h => adj2 h⟩, fun i j h => Fin.ext (inj _ _ i.isLt j.isLt h)⟩⟩

theorem alt_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) (Q : Subgroup (Equiv.Perm V))
    (aut : ∀ σ ∈ Q, ∀ i j, G.Adj i j → G.Adj (σ i) (σ j))
    (v : V) (reg : ∀ σ ∈ Q, σ v = v → σ = 1)
    (a b : Equiv.Perm V) (ha : a ∈ Q) (hb : b ∈ Q) (haa : a*a = 1) (hbb : b*b = 1)
    (hva : G.Adj v (a v)) (hvb : G.Adj v (b v)) (hab : a v ≠ b v) :
    SimpleGraph.cycleGraph (2 * orderOf (a*b)) ⊑ G ∧ 2 * orderOf (a*b) ≤ Fintype.card V ∧
      2 ≤ orderOf (a*b) := by
  have a1 : a ≠ 1 := fun e => hva.ne (by rw [e]; rfl)
  have b1 : b ≠ 1 := fun e => hvb.ne (by rw [e]; rfl)
  have hab1 : a*b ≠ 1 := by
    intro e
    have hba : b = a := by
      have h2 := congrArg (a * ·) e
      simp only [← mul_assoc, haa, one_mul, mul_one] at h2
      exact h2
    exact hab (by rw [hba])
  have opos : 0 < orderOf (a*b) := orderOf_pos _
  have o2 : 2 ≤ orderOf (a*b) := by
    have : orderOf (a*b) ≠ 1 := fun e => hab1 (orderOf_eq_one_iff.1 e)
    omega
  set o := orderOf (a*b) with ho
  have xQ : ∀ k : ℕ, (a*b)^k ∈ Q := fun k => Q.pow_mem (Q.mul_mem ha hb) k
  let g : ℕ → Equiv.Perm V := fun i => (a*b)^(i/2) * a^(i%2)
  have gQ : ∀ i, g i ∈ Q := fun i => Q.mul_mem (xQ _) (Q.pow_mem ha _)
  let f : ℕ → V := fun i => g i v
  have ev : ∀ k, g (2*k) = (a*b)^k := by
    intro k; simp only [g]; rw [show 2*k/2 = k by omega, show 2*k%2 = 0 by omega, pow_zero, mul_one]
  have od : ∀ k, g (2*k+1) = (a*b)^k * a := by
    intro k; simp only [g]; rw [show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega, pow_one]
  have adj : ∀ i, G.Adj (f i) (f (i+1)) := by
    intro i
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · simp only [f, ev, od, Equiv.Perm.mul_apply]
      exact aut _ (xQ k) _ _ hva
    · have e2 : g (2*k+1+1) = (a*b)^k * a * b := by
        rw [show 2*k+1+1 = 2*(k+1) by ring, ev, pow_succ, mul_assoc]
      simp only [f, od, e2, Equiv.Perm.mul_apply]
      exact aut _ (Q.mul_mem (xQ k) ha) _ _ hvb
  have per : f (2*o) = f 0 := by
    simp only [f]
    rw [ev, ho, pow_orderOf_eq_one]
    simp [g]
  have geq : ∀ i j, f i = f j → g i = g j := by
    intro i j e
    have h1 : (g i)⁻¹ * g j = 1 := reg _ (Q.mul_mem (Q.inv_mem (gQ i)) (gQ j)) (by
      simp only [f] at e
      rw [Equiv.Perm.mul_apply, ← e]; simp)
    exact (inv_mul_eq_one.1 h1)
  have md : ∀ k l : ℕ, k < o → l < o → (a*b)^k = (a*b)^l → k = l := by
    intro k l hk hl hkl
    have h3 := pow_inj_mod.1 hkl
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h3
    exact h3
  have inj : ∀ i j, i < 2*o → j < 2*o → f i = f j → i = j := by
    intro i j hi hj e
    have hg := geq i j e
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
    · rw [ev, ev] at hg; have := md _ _ (by omega) (by omega) hg; omega
    · rw [ev, od] at hg; exact absurd hg.symm (alt_ne a b haa hbb a1 b1 _ _)
    · rw [od, ev] at hg; exact absurd hg (alt_ne a b haa hbb a1 b1 _ _)
    · rw [od, od] at hg; have := md _ _ (by omega) (by omega) (mul_right_cancel hg); omega
  refine ⟨cyc_copy G (2*o) (by omega) f (fun i _ => adj i) per inj, ?_, o2⟩
  have hinj : Function.Injective (fun i : Fin (2*o) => f i.val) :=
    fun i j h => Fin.ext (inj _ _ i.isLt j.isLt h)
  simpa using Fintype.card_le_of_injective _ hinj

theorem orbit_cycle {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V)
    (hσ : ∀ i j, G.Adj i j → G.Adj (σ i) (σ j)) (k : ℕ) (hk : σ ^ (2^k) = 1)
    (v : V) (hv : G.Adj v (σ v)) :
    ∃ m, 1 ≤ m ∧ Function.minimalPeriod σ v = 2^m ∧ (2 ≤ m → cycleGraph (2^m) ⊑ G) := by
  have hper : Function.IsPeriodicPt σ (2^k) v := by
    show (⇑σ)^[2^k] v = v
    rw [Equiv.Perm.iterate_eq_pow, hk]; rfl
  obtain ⟨m, -, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hper.minimalPeriod_dvd
  have adjs : ∀ i, G.Adj ((⇑σ)^[i] v) ((⇑σ)^[i+1] v) := by
    intro i
    induction i with
    | zero => exact hv
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hσ _ _ ih
  refine ⟨m, ?_, hp, ?_⟩
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      rw [h0, pow_zero] at hp
      have fx : σ v = v := Function.minimalPeriod_eq_one_iff_isFixedPt.1 hp
      rw [fx] at hv
      exact hv.ne rfl
    · exact h0
  · intro hm
    have h4 : 2^2 ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
    have hcl := Function.iterate_minimalPeriod (f := ⇑σ) (x := v)
    rw [hp] at hcl
    refine cyc_copy G (2^m) (by omega) (fun i => (⇑σ)^[i] v) (fun i _ => adjs i) hcl ?_
    intro i j hi hj h
    exact Function.iterate_injOn_Iio_minimalPeriod
      (show i ∈ Set.Iio (Function.minimalPeriod (⇑σ) v) by rw [hp]; exact hi)
      (show j ∈ Set.Iio (Function.minimalPeriod (⇑σ) v) by rw [hp]; exact hj) h

theorem caseI {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : ∀ i j, G.Adj i j → G.Adj (σ i) (σ j))
    (v : V) (hv : G.Adj v (σ v)) (deg : G.degree v = 3)
    (tr : ∀ w, ∃ i : ℕ, (⇑σ)^[i] v = w) : cycleGraph 4 ⊑ G := by
  obtain ⟨w, hadjw, hw1, hw2⟩ : ∃ w, G.Adj v w ∧ w ≠ σ v ∧ w ≠ σ.symm v := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset v ⊆ {σ v, σ.symm v} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases e : w = σ v
      · simp [e]
      · simp [hcon w hw e]
    have := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, deg] at this
    have h2 : ({σ v, σ.symm v} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨i, hi⟩ := tr w
  obtain ⟨h, hinj, hc, hadj, hvw⟩ : ∃ h : V → V, Function.Injective h ∧
      (∀ x, σ (h x) = h (σ x)) ∧ (∀ a b, G.Adj a b → G.Adj (h a) (h b)) ∧ h v = w := by
    refine ⟨(⇑σ)^[i], σ.injective.iterate i, ?_, ?_, hi⟩
    · intro x
      exact (Function.iterate_succ_apply' σ i x).symm.trans (Function.iterate_succ_apply σ i x)
    · clear hi
      induction i with
      | zero => intro a b hab; exact hab
      | succ n ih =>
        intro a b hab
        simpa only [Function.iterate_succ_apply] using ih _ _ (hσ _ _ hab)
  subst hvw
  have n1 : v ≠ σ v := G.ne_of_adj hv
  have n3 : v ≠ h v := G.ne_of_adj hadjw
  have n2 : v ≠ h (σ v) := by
    intro e
    apply hw2
    rw [Equiv.eq_symm_apply, hc]
    exact e.symm
  have n4 : σ v ≠ h (σ v) := fun e => n3 (σ.injective (e.trans (hc v).symm))
  have n5 : σ v ≠ h v := fun e => hw1 e.symm
  have n6 : h (σ v) ≠ h v := fun e => n1 (hinj e).symm
  have a12 : G.Adj (σ v) (h (σ v)) := by
    rw [← hc]; exact hσ _ _ hadjw
  refine cyc_copy G 4 (by norm_num)
    (fun n => match n with | 0 => v | 1 => σ v | 2 => h (σ v) | 3 => h v | _ => v) ?_ rfl ?_
  · intro i hi
    interval_cases i
    · exact hv
    · exact a12
    · exact hadj _ _ hv.symm
    · exact hadjw.symm
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> intro e <;>
      first
        | rfl
        | exact absurd e n1 | exact absurd e.symm n1
        | exact absurd e n2 | exact absurd e.symm n2
        | exact absurd e n3 | exact absurd e.symm n3
        | exact absurd e n4 | exact absurd e.symm n4
        | exact absurd e n5 | exact absurd e.symm n5
        | exact absurd e n6 | exact absurd e.symm n6

theorem sylow_trans {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (hV : Nat.card V = 2^t) (tr : ∀ i j, ∃ f : G ≃g G, f i = j) (v : V) :
    ∃ Q : Subgroup (Equiv.Perm V), (∀ σ ∈ Q, ∃ k : ℕ, σ ^ (2^k) = 1) ∧
      (∀ σ ∈ Q, ∀ i j, G.Adj i j → G.Adj (σ i) (σ j)) ∧ (∀ w, ∃ σ ∈ Q, σ v = w) := by
  let A : Subgroup (Equiv.Perm V) :=
    { carrier := {σ | ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j}
      mul_mem' := fun {a b} ha hb i j => (ha (b i) (b j)).trans (hb i j)
      one_mem' := fun i j => Iff.rfl
      inv_mem' := fun {a} ha i j => (ha (a⁻¹ i) (a⁻¹ j)).symm.trans (by simp) }
  have trA : MulAction.orbit ↥A v = Set.univ := by
    ext w
    simp only [Set.mem_univ, iff_true]
    obtain ⟨f, hf⟩ := tr v w
    exact ⟨⟨f.toEquiv, fun i j => f.map_adj_iff⟩, hf⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 ↥A))
  let S : Subgroup ↥A := MulAction.stabilizer ↥A v
  have hS : S.index = 2^t := by
    rw [MulAction.index_stabilizer, trA, Set.ncard_univ, hV]
  have hP : ¬ 2 ∣ P.1.index := P.not_dvd_index
  have e1 := Subgroup.relIndex_mul_index (inf_le_left : P.1 ⊓ S ≤ P.1)
  have e2 := Subgroup.relIndex_mul_index (inf_le_right : P.1 ⊓ S ≤ S)
  have hdvd : 2^t ∣ (P.1 ⊓ S).relIndex P.1 := by
    have h1 : 2^t ∣ (P.1 ⊓ S).relIndex P.1 * P.1.index := by
      rw [e1, ← e2, hS]; exact dvd_mul_left _ _
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hP)) h1
  have hst : MulAction.stabilizer ↥P.1 v = (P.1 ⊓ S).subgroupOf P.1 := by
    ext p
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩
  have hO : 2^t ∣ (MulAction.orbit ↥P.1 v).ncard := by
    rw [← MulAction.index_stabilizer, hst]; exact hdvd
  have hOu : MulAction.orbit ↥P.1 v = Set.univ := by
    by_contra hne
    have hlt := Set.ncard_lt_card hne
    rw [hV] at hlt
    have h0 := Nat.eq_zero_of_dvd_of_lt hO hlt
    rw [Set.ncard_eq_zero] at h0
    have hmem := MulAction.mem_orbit_self (M := ↥P.1) v
    rw [h0] at hmem
    exact hmem
  refine ⟨P.1.map A.subtype, ?_, ?_, ?_⟩
  · rintro σ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hx⟩
    refine ⟨k, ?_⟩
    have h2 := congrArg (fun y : ↥P.1 => ((y : ↥A) : Equiv.Perm V)) hk
    simpa using h2
  · rintro σ ⟨x, hx, rfl⟩ i j hij
    exact (x.2 i j).2 hij
  · intro w
    have hw : w ∈ MulAction.orbit ↥P.1 v := by rw [hOu]; exact Set.mem_univ w
    obtain ⟨p, hp⟩ := hw
    exact ⟨A.subtype p.1, Subgroup.mem_map_of_mem _ p.2, hp⟩

theorem stepA {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 3 ≤ t) (hV : Fintype.card V = 2^t) (deg : ∀ v, G.degree v = 3)
    (noshort : ∀ j : ℕ, 2 ≤ j → j < t → ¬ cycleGraph (2^j) ⊑ G)
    (σ : Equiv.Perm V) (hσ : ∀ i j, G.Adj i j → G.Adj (σ i) (σ j)) (k : ℕ) (hk : σ ^ (2^k) = 1)
    (u : V) (hu : G.Adj u (σ u)) : σ (σ u) = u := by
  obtain ⟨m, hm1, hp, hcyc⟩ := orbit_cycle G σ hσ k hk u hu
  have hinj : Function.Injective (fun i : Fin (Function.minimalPeriod σ u) => (⇑σ)^[i.val] u) :=
    fun i j h => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 i.isLt)
      (Set.mem_Iio.2 j.isLt) h)
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, hp, hV] at hle
  have hmt : m ≤ t := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hc
    omega
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · have hm : m = 1 := by omega
    have hcl := Function.iterate_minimalPeriod (f := ⇑σ) (x := u)
    rw [hp, hm] at hcl
    simpa using hcl
  · rcases Nat.lt_or_ge m t with h3 | h3
    · exact absurd (hcyc h2) (noshort m h2 h3)
    · exfalso
      have hbij : Function.Bijective
          (fun i : Fin (Function.minimalPeriod σ u) => (⇑σ)^[i.val] u) := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [Fintype.card_fin, hp, hV, show m = t by omega]
      have tr : ∀ w, ∃ i : ℕ, (⇑σ)^[i] u = w := fun w => by
        obtain ⟨i, hi⟩ := hbij.2 w
        exact ⟨i.val, hi⟩
      have c4 := caseI G σ hσ u hu (deg u) tr
      exact noshort 2 le_rfl (by omega) (by simpa using c4)

theorem core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 3 ≤ t) (hV : Fintype.card V = 2^t) (deg : ∀ v, G.degree v = 3)
    (conn : G.Preconnected) (tr : ∀ i j, ∃ f : G ≃g G, f i = j)
    (noshort : ∀ j : ℕ, 2 ≤ j → j < t → ¬ cycleGraph (2^j) ⊑ G) : False := by
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, hV]; positivity
  obtain ⟨v⟩ := hne
  obtain ⟨Q, hQ2, aut, tQ⟩ := sylow_trans G t (by rw [Nat.card_eq_fintype_card, hV]) tr v
  have A : ∀ σ ∈ Q, ∀ u, G.Adj u (σ u) → σ (σ u) = u := by
    intro σ hσ u hu
    obtain ⟨k, hk⟩ := hQ2 σ hσ
    exact stepA G t ht hV deg noshort σ (aut σ hσ) k hk u hu
  have trQ : ∀ u w, ∃ s ∈ Q, s u = w := by
    intro u w
    obtain ⟨σ, hσ, rfl⟩ := tQ u
    obtain ⟨τ, hτ, rfl⟩ := tQ w
    exact ⟨τ * σ⁻¹, Q.mul_mem hτ (Q.inv_mem hσ), by simp⟩
  have fix : ∀ g ∈ Q, ∀ u w, g u = u → G.Adj u w → g w = w := by
    intro g hg u w hgu huw
    obtain ⟨s, hs, hsu⟩ := trQ u w
    have A1 := A s hs u (by rw [hsu]; exact huw)
    have A2 := A (s*g) (Q.mul_mem hs hg) u
      (by simp only [Equiv.Perm.mul_apply, hgu, hsu]; exact huw)
    simp only [Equiv.Perm.mul_apply, hgu, hsu] at A1 A2
    exact s.injective (A2.trans A1.symm)
  have reg : ∀ g ∈ Q, g v = v → g = 1 := by
    intro g hg hgv
    have prop : ∀ {x y : V} (p : G.Walk x y), g x = x → g y = y := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun hx => ih (fix g hg _ _ hx h)
    ext w
    obtain ⟨p⟩ := conn v w
    simpa using prop p hgv
  have hcard : (G.neighborFinset v).card = 3 := by rw [G.card_neighborFinset_eq_degree, deg]
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := Finset.card_eq_three.1 hcard
  have adjv : ∀ w, w ∈ ({x, y, z} : Finset V) → G.Adj v w := fun w hw => by
    rw [← hN, mem_neighborFinset] at hw; exact hw
  have hvx : G.Adj v x := adjv x (by simp)
  have hvy : G.Adj v y := adjv y (by simp)
  have hvz : G.Adj v z := adjv z (by simp)
  obtain ⟨a, ha, hav⟩ := tQ x
  obtain ⟨b, hb, hbv⟩ := tQ y
  obtain ⟨c, hc, hcv⟩ := tQ z
  have inv : ∀ s ∈ Q, G.Adj v (s v) → s * s = 1 := fun s hs h =>
    reg _ (Q.mul_mem hs hs) (by rw [Equiv.Perm.mul_apply]; exact A s hs v h)
  have ava : G.Adj v (a v) := by rw [hav]; exact hvx
  have bvb : G.Adj v (b v) := by rw [hbv]; exact hvy
  have cvc : G.Adj v (c v) := by rw [hcv]; exact hvz
  have haa := inv a ha ava
  have hbb := inv b hb bvb
  have hcc := inv c hc cvc
  have ord : ∀ p q : Equiv.Perm V, p ∈ Q → q ∈ Q → p * p = 1 → q * q = 1 →
      G.Adj v (p v) → G.Adj v (q v) → p v ≠ q v → orderOf (p*q) = 2^(t-1) := by
    intro p q hp hq hpp hqq hpv hqv hpq
    obtain ⟨cyc, le, o2⟩ := alt_cycle G Q aut v reg p q hp hq hpp hqq hpv hqv hpq
    obtain ⟨k, hk⟩ := hQ2 _ (Q.mul_mem hp hq)
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hk)
    rw [he] at cyc le o2
    rw [he]
    have e1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at o2; norm_num at o2
      · exact h
    have c' : cycleGraph (2^(e+1)) ⊑ G := by rw [pow_succ']; exact cyc
    rw [hV, ← pow_succ'] at le
    have l1 : e + 1 ≤ t := by
      by_contra hc
      push_neg at hc
      have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hc
      omega
    have l2 : ¬ e + 1 < t := fun hlt => noshort (e+1) (by omega) hlt c'
    congr 1
    omega
  have oab := ord a b ha hb haa hbb ava bvb (by rw [hav, hbv]; exact hxy)
  have oac := ord a c ha hc haa hcc ava cvc (by rw [hav, hcv]; exact hxz)
  have obc := ord b c hb hc hbb hcc bvb cvc (by rw [hbv, hcv]; exact hyz)
  have cardQ : Nat.card Q = 2^t := by
    rw [← hV, ← Nat.card_eq_fintype_card]
    apply Nat.card_eq_of_bijective (fun s : Q => (s : Equiv.Perm V) v)
    constructor
    · intro s s' h
      have h1 : (s : Equiv.Perm V)⁻¹ * s' = 1 :=
        reg _ (Q.mul_mem (Q.inv_mem s.2) s'.2) (by
          simp only at h
          rw [Equiv.Perm.mul_apply, ← h]; simp)
      exact Subtype.ext (inv_mul_eq_one.1 h1)
    · intro w
      obtain ⟨s, hs, rfl⟩ := tQ w
      exact ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t-3, by omega⟩
  have e2 : 2^(s+3-1) = 2 * 2^(s+1) := by rw [show s+3-1 = s+2 by omega]; ring
  have o' : ∀ p q : Equiv.Perm V, ∀ hp : p ∈ Q, ∀ hq : q ∈ Q, orderOf (p*q) = 2^(s+3-1) →
      orderOf ((⟨p, hp⟩ : Q) * ⟨q, hq⟩) = 2 * 2^(s+1) := by
    intro p q hp hq h
    have h2 := orderOf_injective Q.subtype Subtype.coe_injective ((⟨p, hp⟩ : Q) * ⟨q, hq⟩)
    rw [← h2]
    exact h.trans e2
  exact three_inv (⟨a, ha⟩ : Q) ⟨b, hb⟩ ⟨c, hc⟩ (Subtype.ext haa) (Subtype.ext hbb) (2^(s+1))
    (by rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega)
    (by rw [cardQ]; ring) (o' a b ha hb oab) (o' a c ha hc oac) (o' b c hb hc obc)

end E64v

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro t ht D _ deg mate inv chord edges trans _ _ _ noshort
  exfalso
  have conn : D.Preconnected := by
    refine SimpleGraph.cycleGraph_preconnected.mono ?_
    intro i j h
    exact (edges i j).2 (Or.inl h)
  exact E64v.core D t (by omega) (by simp) deg conn trans noshort

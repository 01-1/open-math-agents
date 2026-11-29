import OMAStatements.S_oeis_a297475

/-! A reduction of Torlach Rush’s two inverse-totient conjectures (OEIS A297475).
The endpoints differ by a factor of two as observed by Rush. The pairs and quartets
count actual elements of the source fiber, including its unique odd solution. -/

namespace Rush
open OMA.S_oeis_a297475

theorem endpoints {k : ℕ} (hk : InSeq k) :
    let u := sInf (S k)
    u ∈ S k ∧ Odd u ∧ sSup (S k) = 2*u ∧ ∀ x ∈ S k, Odd x → x = u := by
  obtain ⟨hc,hdvd⟩ := hk
  have hf := Set.finite_of_ncard_pos (s:=S k) (by omega)
  have hn := Set.nonempty_of_ncard_ne_zero (s:=S k) (by omega)
  have lo := Nat.sInf_mem hn
  have hi := Nat.sSup_mem hn hf.bddAbove
  have hlt : sInf (S k) < sSup (S k) := by
    by_contra! hh
    have hsub : S k ⊆ {sInf (S k)} := by
      intro x hx
      have hi' := le_csSup hf.bddAbove hx
      have lo' := Nat.sInf_le hx
      exact Set.mem_singleton_iff.mpr (by omega)
    have h := Set.ncard_le_ncard hsub
    simp at h
    omega
  have hφ : (sInf (S k)).totient = (sSup (S k)).totient := lo.2.trans hi.2.symm
  have eq := (Nat.eq_or_eq_of_totient_eq_totient hdvd hφ).resolve_left (by omega)
  have hOdd : Odd (sInf (S k)) := by
    rcases Nat.even_or_odd (sInf (S k)) with h|h
    · exact False.elim ((Nat.ne_of_lt hlt) (h.eq_of_totient_eq_totient hdvd hφ))
    · exact h
  refine ⟨lo,hOdd,eq.symm,?_⟩
  intro x hx ho
  have h2 : 2*x ∈ S k := ⟨by have := hx.1; omega,(Nat.totient_two_mul_of_odd ho).trans hx.2⟩
  have hu := le_csSup hf.bddAbove h2
  have hl := Nat.sInf_le hx
  omega
end Rush

namespace Rush
open OMA.S_oeis_a297475
private theorem density_bound (b a : ℕ) : (b*a).totient ≤ b * a.totient := by
  induction b using Nat.recOnMul generalizing a with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p∣a
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
  | mul c d hc hd =>
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact (hc (d*a)).trans (Nat.mul_le_mul_left _ (hd a))

/-- If twice the least inverse is smaller than three times its totient,
the entire fiber consists of that odd inverse and its double. -/
theorem two_below_threshold {k : ℕ} (hk : InSeq k) (h : 2*sInf (S k)<3*k) :
    (S k).ncard = 2 := by
  obtain ⟨hu,ho,hm,unique⟩ := endpoints hk
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have no6 {z : ℕ} (hz : z∈S k) : ¬6∣z := by
    rintro ⟨b,rfl⟩
    have hphi := hz.2
    have le := density_bound b 6
    rw [Nat.mul_comm b 6,show Nat.totient 6=2 by decide,hphi] at le
    have max := le_csSup hf.bddAbove hz
    omega
  have no4 {z : ℕ} (hz : z∈S k) : ¬4∣z := by
    rintro ⟨b,rfl⟩
    have n6 := no6 hz
    have hp : ¬3∣(2*b) := by omega
    have hphi := hz.2
    have hh : (6*b).totient = (4*b).totient := by
      rw [show 6*b=3*(2*b) by omega,show 4*b=2*(2*b) by omega,
        Nat.totient_mul_of_prime_of_not_dvd (n:=2*b) (by decide : Nat.Prime 3) hp,
        Nat.totient_mul_of_prime_of_dvd (n:=2*b) Nat.prime_two (by omega)]
    exact no6 (show 6*b∈S k from ⟨by have := hz.1;omega,hh.trans hphi⟩) (by omega)
  apply Set.ncard_eq_two.mpr
  refine ⟨sInf (S k),2*sInf (S k),by have := hu.1;omega,?_⟩
  ext x; constructor
  · intro hx
    have h4 := no4 hx
    by_cases h2 : 2∣x
    · obtain ⟨b,rfl⟩ := h2
      have hbo : Odd b := by rw [Nat.odd_iff];omega
      have hb : b∈S k := ⟨by have := hx.1;omega,(Nat.totient_two_mul_of_odd hbo).symm.trans hx.2⟩
      rw [unique b hb hbo]
      simp
    · exact Or.inl (unique _ hx (by rw [Nat.odd_iff];omega))
  · rintro (rfl|hx)
    · exact hu
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨by have := hu.1;omega,(Nat.totient_two_mul_of_odd ho).trans hu.2⟩
end Rush

namespace Rush
open OMA.S_oeis_a297475

private def PairBase (k : ℕ) := {t : ℕ // ¬3∣t ∧ 4*t∈S k}

private theorem phi_pair (t : ℕ) (ht : ¬3 ∣ t) : (6*t).totient=(4*t).totient := by
  rw [show 6*t=3*(2*t) by omega,show 4*t=2*(2*t) by omega,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by omega),
    Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega)]

private def pairMap (k : ℕ) (w : Bool × PairBase k) : {x : ℕ // x∈S k ∧ 2∣x} := by
  obtain ⟨i,t⟩ := w
  have hp := t.property.2.1
  cases i
  · exact ⟨4*t.val,t.property.2,by omega⟩
  · exact ⟨6*t.val,⟨by omega,(phi_pair _ t.property.1).trans t.property.2.2⟩,by omega⟩

private theorem pairMap_inj (k : ℕ) : Function.Injective (pairMap k) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ hh
  have := t.property.1; have := s.property.1
  have e := congrArg Subtype.val hh
  cases i <;> cases j <;> simp [pairMap] at e <;> first | congr 1; exact Subtype.ext (by omega) | omega

theorem odd_of_three {k : ℕ} (hk : InSeq k) (h3k : ¬3 ∣ k)
    (h3 : 3∣sInf (S k)) : Odd (S k).ncard := by
  classical
  have ⟨hm,ho,_,unique⟩ := endpoints hk
  let E : Set ℕ := {x | x∈S k ∧ 2∣x}
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have ef : E.Finite := hf.subset fun _ hx => hx.1
  have nu : sInf (S k) ∉ E := by
    intro h; have hd := h.2;rw [Nat.odd_iff] at ho; omega
  have split : S k = insert (sInf (S k)) E := by
    ext x; constructor
    · intro hx
      rcases Nat.even_or_odd x with h|h
      · exact Or.inr ⟨hx,by rw [Nat.even_iff] at h;omega⟩
      · exact Or.inl (unique x hx h)
    · rintro (rfl|h)
      · exact hm
      · exact h.1
  have onto : Function.Surjective (pairMap k) := by
    rintro ⟨x,hx,he⟩
    have hp := hx.1; have hφ := hx.2
    by_cases ha : 3∣x
    · have h9 : ¬9∣x := by
        intro hy
        have w := Nat.totient_dvd_of_dvd hy
        rw [show Nat.totient 9 = 6 by decide,hφ] at w
        omega
      let t := x/6
      have e : 6*t=x := by dsimp [t];omega
      have ht : ¬3∣t := by omega
      have hh : 4*t∈S k := ⟨by omega,(phi_pair _ ht).symm.trans (e ▸ hφ)⟩
      exact ⟨⟨true,⟨t,ht,hh⟩⟩,Subtype.ext e⟩
    · have h4 : 4∣x := by
        by_contra! h
        obtain ⟨b,rfl⟩ := he
        have hb : Odd b := by rw [Nat.odd_iff];omega
        have hh : b∈S k := ⟨by omega,(Nat.totient_two_mul_of_odd hb).symm.trans hφ⟩
        have := unique _ hh hb
        omega
      obtain ⟨t,rfl⟩ := h4
      exact ⟨⟨false,⟨t,by omega,hx⟩⟩,rfl⟩
  have eqv : (Bool × PairBase k) ≃ E := Equiv.ofBijective (pairMap k) ⟨pairMap_inj _,onto⟩
  have cardE : E.ncard=2*Nat.card (PairBase k) := by
    rw [←Nat.card_coe_set_eq,←Nat.card_congr eqv,Nat.card_prod]
    simp
  rw [split,Set.ncard_insert_of_notMem nu ef,cardE,Nat.odd_iff]
  omega
end Rush

namespace Rush
open OMA.S_oeis_a297475
private abbrev unit15 (z : ℕ) : Prop := ¬3 ∣ z ∧ ¬5 ∣ z

private theorem phi2e (z : ℕ) (hz : 2 ∣ z) : (2*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_dvd (by decide) hz
private theorem phi3 (z : ℕ) (hz : ¬3 ∣ z) : (3*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi5 (z : ℕ) (hz : ¬5 ∣ z) : (5*z).totient = 4*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi4e (z : ℕ) (hz : 2 ∣ z) : (4*z).totient = 4*z.totient := by
  rw [show 4*z=2*(2*z) by omega,phi2e _ (by omega),phi2e _ hz];omega
private theorem phi8e (z : ℕ) (hz : 2 ∣ z) : (8*z).totient = 8*z.totient := by
  rw [show 8*z=2*(4*z) by omega,phi2e _ (by omega),phi4e _ hz];omega
private theorem phi15 (z : ℕ) (hu : unit15 z) : (15*z).totient = 8*z.totient := by
  obtain ⟨a,b⟩ := hu
  rw [show 15*z=3*(5*z) by omega,phi3 _ (by omega),phi5 _ b];omega

private theorem squarefree35 {k x : ℕ} (hk : unit15 k) (hx : x∈S k) :
    ¬9 ∣ x ∧ ¬25 ∣ x := by
  obtain ⟨h3,h5⟩ := hk
  have hf := hx.2
  constructor
  · intro h
    have dv := Nat.totient_dvd_of_dvd h
    rw [show Nat.totient 9 = 6 by decide,hf] at dv
    omega
  · intro h
    have dv := Nat.totient_dvd_of_dvd h
    rw [show Nat.totient 25 = 20 by decide,hf] at dv
    omega

theorem three_of_five {k : ℕ} (hk : InSeq k) (h5k : ¬5 ∣ k) (h5 : 5 ∣ sInf (S k)) :
    3 ∣ sInf (S k) := by
  let u := sInf (S k)
  obtain ⟨hu,ho,hmax,_⟩ := endpoints hk
  obtain ⟨b,hb⟩ := h5
  have hφ : (5*b).totient=k := hb ▸ hu.2
  have hb0 : 0 < b := by have := hu.1;omega
  have hbo : Odd b := by rw [Nat.odd_iff] at ho ⊢; omega
  have h5b : ¬5 ∣ b := by
    intro h
    have hf := Nat.totient_mul_of_prime_of_dvd (p:=5) (by decide) h
    omega
  by_contra! h
  have h3b : ¬3∣b := by omega
  have hφ4 : (4*b).totient=2*b.totient := by
    rw [show 4*b=2*(2*b) by omega, phi2e _ (by omega),Nat.totient_two_mul_of_odd hbo]
  have hφ12 : (12*b).totient=k := by
    rw [show 12*b=3*(4*b) by omega,phi3 _ (by omega),hφ4]
    rw [phi5 b h5b] at hφ;omega
  have hle := le_csSup ((Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)).bddAbove)
    (show 12*b∈S k from ⟨by omega,hφ12⟩)
  omega

private theorem root_dvd {k z : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (h5 : 5 ∣ sInf (S k)) (hz : z∈S k) (he : 2 ∣ z) (hu : unit15 z) :
    16 ∣ z := by
  have ⟨_,_,_,unique⟩ := endpoints hk
  have ⟨hz0,hφ⟩ := hz
  have ⟨h3z,h5z⟩ := hu
  by_contra! h16
  by_cases h4 : 4 ∣ z
  · by_cases h8 : 8 ∣ z
    · obtain ⟨b,rfl⟩ := h8
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (8*b).totient=4*b.totient := by
        rw [show 8*b=4*(2*b) by omega,phi4e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 5*b ∈ S k := ⟨by omega,by rw [phi5 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
    · obtain ⟨b,rfl⟩ := h4
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (4*b).totient=2*b.totient := by
        rw [show 4*b=2*(2*b) by omega,phi2e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 3*b ∈ S k := ⟨by omega,by rw [phi3 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
  · obtain ⟨b,rfl⟩ := he
    have ho : Odd b := by rw [Nat.odd_iff]; omega
    have hx : b∈S k := ⟨by omega, (Nat.totient_two_mul_of_odd ho).symm.trans hφ⟩
    have := unique _ hx ho
    omega

private def scale (i : Fin 4) : ℕ := ![16,24,20,30] i

private theorem scaled_phi (t : ℕ) (hu : unit15 t) (i : Fin 4) :
    (scale i*t).totient = (16*t).totient := by
  obtain ⟨ha,hb⟩ := hu
  have h16 : (16*t).totient = 8*(2*t).totient := by
    rw [show 16*t=8*(2*t) by omega, phi8e _ (by omega)]
  fin_cases i
  · rfl
  · change (24*t).totient=_
    rw [show 24*t=3*(4*(2*t)) by omega,phi3 _ (by omega),phi4e _ (by omega),h16];omega
  · change (20*t).totient=_
    rw [show 20*t=5*(2*(2*t)) by omega,phi5 _ (by omega),phi2e _ (by omega),h16];omega
  · change (30*t).totient=_
    rw [show 30*t=15*(2*t) by omega,phi15 _ ⟨by omega,by omega⟩,h16]

private theorem partition {k x : ℕ} (hk : InSeq k) (hu : unit15 k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) (hx : x∈S k) (he : 2∣x) :
    ∃ (i : Fin 4) (t : ℕ), unit15 t ∧ scale i*t=x := by
  have ⟨h9,h25⟩ := squarefree35 hu hx
  have ⟨hx0,hxφ⟩ := hx
  by_cases a : 3∣x <;> by_cases b : 5∣x
  · exact ⟨3,x/30,⟨by omega,by omega⟩,show 30*(x/30)=x by omega⟩
  · obtain ⟨z, rfl⟩ := a
    have u : unit15 (2*z) := ⟨by omega,by omega⟩
    have hf : (2*z).totient=k := by
      rw [phi2e _ (by omega)];rw [phi3 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h3 h5 (show 2*z ∈ S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨1,z/8,⟨by omega,by omega⟩,show 24*(z/8)=3*z by omega⟩
  · obtain ⟨z,rfl⟩ := b
    have u : unit15 (4*z) := ⟨by omega,by omega⟩
    have hf : (4*z).totient=k := by
      rw [phi4e _ (by omega)];rw [phi5 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h3 h5 (show 4*z∈S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨2,z/4,⟨by omega,by omega⟩,show 20*(z/4)=5*z by omega⟩
  · have dv := root_dvd hk h3 h5 hx he ⟨a,b⟩
    exact ⟨0,x/16,⟨by omega,by omega⟩,show 16*(x/16)=x by omega⟩

private def Base (k : ℕ) := {t : ℕ // unit15 t ∧ 16*t∈S k}

private def fromBlock (k : ℕ) (v : Fin 4 × Base k) : {x : ℕ // x∈S k ∧ 2∣x} :=
  by
    rcases v with ⟨i,t⟩
    have hp := t.property.2.1
    have ht : 0<t.val := by omega
    refine ⟨scale i*t.val, ⟨?_, (scaled_phi _ t.property.1 i).trans t.property.2.2⟩,?_⟩
    · fin_cases i <;> norm_num [scale] <;> omega
    · fin_cases i <;> norm_num [scale] <;> omega

private theorem fromBlock_inj (k : ℕ) : Function.Injective (fromBlock k) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ he
  have eq : scale i*t.val=scale j*s.val := congrArg Subtype.val he
  have ⟨t3,t5⟩ := t.property.1
  have ⟨s3,s5⟩ := s.property.1
  have ij : i=j := by
    fin_cases i <;> fin_cases j <;> norm_num [scale] at * <;> omega
  subst j
  have ht : t.val=s.val := by fin_cases i <;> norm_num [scale] at eq <;> omega
  rw [Subtype.ext ht]

private theorem fromBlock_surj {k : ℕ} (hk : InSeq k) (hu : unit15 k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) : Function.Surjective (fromBlock k) := by
  rintro ⟨x,hx,he⟩
  obtain ⟨i,t,ht,rfl⟩ := partition hk hu h3 h5 hx he
  have hp : 0<16*t := by
    have h := hx.1
    by_contra! hh; have t0 : t=0 := by omega
    simp [t0] at h
  exact ⟨⟨i,⟨t,ht,hp,(scaled_phi _ ht i).symm.trans hx.2⟩⟩,rfl⟩


/-- Rush's mod-four conclusion for every totient coprime to fifteen. -/
theorem mod_four {k : ℕ} (hk : InSeq k) (h3k : ¬3∣k) (h5k : ¬5∣k)
    (h5 : 5∣sInf (S k)) : (S k).ncard % 4 = 1 := by
  classical
  have ⟨hm,ho,_,unique⟩ := endpoints hk
  let E : Set ℕ := {x | x∈S k ∧ 2∣x}
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have ef : E.Finite := hf.subset fun _ hx => hx.1
  have nu : sInf (S k) ∉ E := by
    intro h
    have hd := h.2
    rw [Nat.odd_iff] at ho
    omega
  have split : S k = insert (sInf (S k)) E := by
    ext x; constructor
    · intro hx
      rcases Nat.even_or_odd x with h|h
      · exact Or.inr ⟨hx,by rw [Nat.even_iff] at h; omega⟩
      · exact Or.inl (unique x hx h)
    · rintro (rfl|h)
      · exact hm
      · exact h.1
  have eqv : (Fin 4 × Base k) ≃ E := Equiv.ofBijective (fromBlock k)
    ⟨fromBlock_inj k,fromBlock_surj hk ⟨h3k,h5k⟩ (three_of_five hk h5k h5) h5⟩
  have cardE : E.ncard=4*Nat.card (Base k) := by
    rw [← Nat.card_coe_set_eq]
    rw [←Nat.card_congr eqv,Nat.card_prod,Nat.card_fin]
  rw [split, Set.ncard_insert_of_notMem nu ef,cardE]
  omega

end Rush


namespace OMA.R_oeis_a297475_R1
open OMA.S_oeis_a297475

/-- The parity question in the remaining range for the smallest inverse totient. -/
def H1 : Prop := ∀ k : ℕ, InSeq k → 3*k ≤ 2*sInf (S k) →
    (3 ∣ k ∨ ¬3 ∣ sInf (S k)) → (S k).ncard = 2 ∨ Odd (S k).ncard

/-- The mod-four question in the remaining range when 3 or 5 divides the totient. -/
def H2 : Prop := ∀ k : ℕ, InSeq k → 3*k ≤ 2*sInf (S k) →
    (3 ∣ k ∨ 5 ∣ k) → 5 ∣ sInf (S k) → (S k).ncard ≠ 2 → (S k).ncard % 4 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297475.main := by
  intro h1 h2
  constructor
  · intro k hk
    by_cases hsmall : 2*sInf (S k) < 3*k
    · exact Or.inl (Rush.two_below_threshold hk hsmall)
    by_cases h3 : 3 ∣ k
    · exact h1 k hk (by omega) (Or.inl h3)
    by_cases hu : 3 ∣ sInf (S k)
    · exact Or.inr (Rush.odd_of_three hk h3 hu)
    · exact h1 k hk (by omega) (Or.inr hu)
  · intro k hk hu _ hcount
    by_cases hsmall : 2*sInf (S k) < 3*k
    · exact (hcount (Rush.two_below_threshold hk hsmall)).elim
    by_cases h3 : 3 ∣ k
    · exact h2 k hk (by omega) (Or.inl h3) hu hcount
    by_cases h5 : 5 ∣ k
    · exact h2 k hk (by omega) (Or.inr h5) hu hcount
    · exact Rush.mod_four hk h3 h5 hu

end OMA.R_oeis_a297475_R1

import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Unit classes for an integral affine form

Lifting modulo the product of the denominator and its radical gives an exact
description and density for the allowed prime classes.
-/

namespace OAI

namespace Erdos970


namespace ErdosInverseCRT
open scoped Classical

noncomputable def crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) : Finset (ZMod (∏ i,m i)) :=
  (Fintype.piFinset E).map (ZMod.prodEquivPi m hcop).symm.toEquiv.toEmbedding

theorem mem_crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (r : ZMod (∏ i,m i)) :
    r ∈ crtResidues m hcop E ↔ ∀ i,(ZMod.prodEquivPi m hcop r) i ∈ E i := by
  constructor
  · intro hr
    obtain ⟨f,hf,hfr⟩ := Finset.mem_map.mp hr
    have he : ZMod.prodEquivPi m hcop r = f := by
      rw [← hfr]
      exact (ZMod.prodEquivPi m hcop).apply_symm_apply f
    rw [he]
    exact Fintype.mem_piFinset.mp hf
  · intro hr
    exact Finset.mem_map.mpr ⟨ZMod.prodEquivPi m hcop r,Fintype.mem_piFinset.mpr hr,
      (ZMod.prodEquivPi m hcop).symm_apply_apply r⟩

theorem crtResidues_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (E : ∀ i,Finset (ZMod (m i))) :
    (crtResidues m hcop E).card = ∏ i,(E i).card := by
  rw [crtResidues,Finset.card_map,Fintype.card_piFinset]

theorem intCast_mem_crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (s : ℤ) :
    (s : ZMod (∏ i,m i)) ∈ crtResidues m hcop E ↔ ∀ i,(s : ZMod (m i)) ∈ E i := by
  rw [mem_crtResidues]
  have he (i : ι) : ZMod.prodEquivPi m hcop (s : ZMod (∏ j,m j)) i = (s : ZMod (m i)) := by
    rw [ZMod.prodEquivPi_apply]
    exact map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))) s
  simp only [he]

end ErdosInverseCRT
end Erdos970
end OAI
namespace OAI

namespace Erdos970

section

open scoped BigOperators
namespace ErdosUnitLifts
open scoped Classical

def radical (D : ℕ) : ℕ := ∏ t ∈ D.primeFactors, t

theorem radical_pos (D : ℕ) : 0 < radical D :=
  Finset.prod_pos (fun _ ht => Nat.pos_of_mem_primeFactors ht)

theorem radical_dvd (D : ℕ) : radical D ∣ D := Nat.prod_primeFactors_dvd D

theorem radical_primeFactors (D : ℕ) : (radical D).primeFactors = D.primeFactors :=
  Nat.primeFactors_prod_primeFactors D

theorem totient_radical (D : ℕ) :
    (radical D).totient = ∏ t ∈ D.primeFactors, (t - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, radical_primeFactors]
  change radical D / radical D * _ = _
  rw [Nat.div_self (radical_pos D), one_mul]

theorem totient_lift_modulus (D : ℕ) (hD : 0 < D) :
    (D * radical D).totient = D * (radical D).totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  rw [Nat.primeFactors_mul hD.ne' (radical_pos D).ne', radical_primeFactors,
    Finset.union_self, totient_radical]
  change D * radical D / radical D * _ = _
  rw [Nat.mul_div_cancel D (radical_pos D)]

theorem totient_lift_modulus' (D : ℕ) (hD : 0 < D) :
    (D * radical D).totient = D.totient * radical D := by
  rw [totient_lift_modulus D hD, totient_radical]
  exact (Nat.totient_mul_prod_primeFactors D).symm

abbrev PrimeIndex (D : ℕ) := {t // t ∈ D.primeFactors}

theorem primeIndex_coprime (D : ℕ) :
    Pairwise (fun t u : PrimeIndex D => Nat.Coprime t.val u.val) := by
  intro t u hne
  exact (Nat.prime_of_mem_primeFactors t.property).coprime_iff_not_dvd.mpr (by
    intro h
    have he := (Nat.prime_of_mem_primeFactors u.property).eq_one_or_self_of_dvd _ h
    rcases he with he | he
    · exact (Nat.prime_of_mem_primeFactors t.property).ne_one he
    · exact hne (Subtype.ext he))

noncomputable def localAllowed (t : ℕ) [NeZero t] (n B a : ℤ) : Finset (ZMod t) :=
  Finset.univ.filter (fun x => (n : ZMod t) + B * x ≠ a)

theorem affine_eq_iff (t : ℕ) (n B a : ℤ) (hB : IsUnit (B : ZMod t))
    (x : ZMod t) :
    (n : ZMod t) + B * x = a ↔ x = (B : ZMod t)⁻¹ * (a - n) := by
  constructor
  · intro h
    calc
      x = (B : ZMod t)⁻¹ * (B * x) := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ hB, one_mul]
      _ = (B : ZMod t)⁻¹ * (a - n) := by congr 1; linear_combination h
  · intro h
    rw [h, ← mul_assoc, ZMod.mul_inv_of_unit _ hB, one_mul]
    ring

theorem localAllowed_card (t : ℕ) [NeZero t] (n B a : ℤ)
    (hB : IsUnit (B : ZMod t)) : (localAllowed t n B a).card = t - 1 := by
  have he : localAllowed t n B a = Finset.univ.erase ((B : ZMod t)⁻¹ * (a - n)) := by
    ext x
    simp [localAllowed, affine_eq_iff t n B a hB]
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

noncomputable def crtNat {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i, Finset (ZMod (m i))) : Finset ℕ :=
  (ErdosInverseCRT.crtResidues m hcop E).image ZMod.val

theorem mem_crtNat {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i, Finset (ZMod (m i))) (hpos : 0 < ∏ i, m i) (k : ℕ) :
    k ∈ crtNat m hcop E ↔ k < ∏ i, m i ∧ ∀ i, (k : ZMod (m i)) ∈ E i := by
  let : NeZero (∏ i, m i) := ⟨hpos.ne'⟩
  constructor
  · intro hk
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    refine ⟨ZMod.val_lt r, ?_⟩
    have hh : (r.val : ZMod (∏ i, m i)) ∈ ErdosInverseCRT.crtResidues m hcop E := by
      simpa using hr
    have hx := ErdosInverseCRT.intCast_mem_crtResidues m hcop E (r.val : ℤ)
    simp only [Int.cast_natCast] at hx
    exact hx.mp hh
  · rintro ⟨hk,he⟩
    apply Finset.mem_image.mpr
    refine ⟨(k : ZMod (∏ i,m i)), ?_, ZMod.val_natCast_of_lt hk⟩
    have hx := ErdosInverseCRT.intCast_mem_crtResidues m hcop E (k : ℤ)
    simp only [Int.cast_natCast] at hx
    exact hx.mpr he

theorem crtNat_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i, Finset (ZMod (m i))) (hpos : 0 < ∏ i, m i) :
    (crtNat m hcop E).card = ∏ i, (E i).card := by
  let : NeZero (∏ i, m i) := ⟨hpos.ne'⟩
  rw [crtNat, Finset.card_image_of_injective _ (ZMod.val_injective _),
    ErdosInverseCRT.crtResidues_card]

noncomputable def allowedK (D : ℕ) (n B : ℤ) (a : ℕ → ℤ) : Finset ℕ :=
  (Finset.range (radical D)).filter (fun k => ∀ t ∈ D.primeFactors,
    ((n + B * k : ℤ) : ZMod t) ≠ a t)

theorem allowedK_card (D : ℕ) (n B : ℤ) (a : ℕ → ℤ)
    (hB : IsUnit (B : ZMod D)) :
    (allowedK D n B a).card = (radical D).totient := by
  let (t : PrimeIndex D) : NeZero t.val := ⟨(Nat.pos_of_mem_primeFactors t.property).ne'⟩
  let m := fun t : PrimeIndex D => t.val
  let E := fun t : PrimeIndex D => localAllowed t.val n B (a t.val)
  have hm : (∏ t : PrimeIndex D, m t) = radical D := by
    exact Finset.prod_coe_sort D.primeFactors (fun t => t)
  have hpos : 0 < ∏ t : PrimeIndex D, m t := hm ▸ radical_pos D
  have he : allowedK D n B a = crtNat m (primeIndex_coprime D) E := by
    ext k
    rw [mem_crtNat m (primeIndex_coprime D) E hpos]
    simp only [allowedK, Finset.mem_filter, Finset.mem_range, hm]
    simp only [E, localAllowed, Finset.mem_filter, Finset.mem_univ, true_and,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    apply and_congr_right
    intro _
    constructor
    · intro h t
      exact h t.val t.property
    · intro h t ht
      exact h ⟨t,ht⟩
  rw [he, crtNat_card m (primeIndex_coprime D) E hpos, totient_radical]
  calc
    (∏ t : PrimeIndex D, (E t).card) = ∏ t : PrimeIndex D, (t.val - 1) := by
      apply Finset.prod_congr rfl
      intro t _
      apply localAllowed_card
      have hd : t.val ∣ D := Nat.dvd_of_mem_primeFactors t.property
      simpa using hB.map (ZMod.castHom hd (ZMod t.val))
    _ = _ := Finset.prod_coe_sort D.primeFactors (fun t => t - 1)

end ErdosUnitLifts

end

section

open scoped BigOperators
namespace ErdosUnitLifts
open scoped Classical

def actualN (D : ℕ) (A B : ℤ) (p : ℕ) : ℤ := (A + B * p) / D

noncomputable def actualClasses (D : ℕ) (A B : ℤ) (a : ℕ → ℤ) : Finset ℕ :=
  (Finset.range (D * radical D)).filter (fun p =>
    (D : ℤ) ∣ A + B * p ∧ ∀ t ∈ D.primeFactors,
      (actualN D A B p : ZMod t) ≠ a t)

noncomputable def baseResidue (D : ℕ) (A B : ℤ) : ℕ :=
  (-(A : ZMod D) * (B : ZMod D)⁻¹).val

theorem baseResidue_lt (D : ℕ) (hD : 0 < D) (A B : ℤ) : baseResidue D A B < D := by
  let : NeZero D := ⟨hD.ne'⟩
  exact ZMod.val_lt _

theorem baseResidue_integral (D : ℕ) (hD : 0 < D) (A B : ℤ)
    (hB : IsUnit (B : ZMod D)) : (D : ℤ) ∣ A + B * baseResidue D A B := by
  let : NeZero D := ⟨hD.ne'⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, baseResidue, ZMod.natCast_zmod_val]
  calc
    (A : ZMod D) + B * (-A * (B : ZMod D)⁻¹) = A - A * (B * (B : ZMod D)⁻¹) := by ring
    _ = 0 := by rw [ZMod.mul_inv_of_unit _ hB]; ring

theorem integral_iff_base_mod (D p0 : ℕ) (hp0 : p0 < D) (A B : ℤ)
    (hB : IsUnit (B : ZMod D)) (h0 : (D : ℤ) ∣ A + B * p0) (p : ℕ) :
    (D : ℤ) ∣ A + B * p ↔ p % D = p0 := by
  have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr h0
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hz0
  have hh : (D : ℤ) ∣ A + B * p ↔ (p : ZMod D) = p0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    constructor
    · intro hp
      apply hB.mul_left_cancel
      linear_combination hp - hz0
    · intro hp
      simpa only [hp] using hz0
  rw [hh, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp0]

theorem base_coprime (D p0 : ℕ) (A B : ℤ)
    (hA : IsUnit (A : ZMod D)) (h0 : (D : ℤ) ∣ A + B * p0) :
    Nat.Coprime p0 D := by
  apply (ZMod.isUnit_iff_coprime p0 D).mp
  have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr h0
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hz0
  have he : (B : ZMod D) * p0 = -A := by linear_combination hz0
  apply isUnit_of_mul_isUnit_right (x := (B : ZMod D))
  rw [he]
  exact hA.neg

theorem actualN_lift (D : ℕ) (hD : 0 < D) (A B : ℤ) (p0 k : ℕ) :
    actualN D A B (p0 + D * k) = actualN D A B p0 + B * k := by
  unfold actualN
  have hn : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : A + B * (p0 + D * k : ℕ) = A + B * p0 + (B * k) * D := by push_cast; ring
  rw [he, Int.add_mul_ediv_right _ _ hn]

theorem lift_coprime (D p0 k : ℕ) (hp : Nat.Coprime p0 D) :
    Nat.Coprime (p0 + D * k) (D * radical D) := by
  have hd : Nat.Coprime (p0 + D * k) D :=
    (Nat.coprime_add_mul_left_left p0 D k).mpr hp
  exact Nat.coprime_mul_iff_right.mpr ⟨hd, Nat.Coprime.coprime_dvd_right (radical_dvd D) hd⟩

theorem canonical_lift_iff (D p0 p : ℕ) (hD : 0 < D) (hp0 : p0 < D) :
    p < D * radical D ∧ p % D = p0 ↔
      ∃ k < radical D, p0 + D * k = p := by
  constructor
  · rintro ⟨hp,hm⟩
    refine ⟨p / D, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hD).mpr (by simpa [Nat.mul_comm] using hp)
    · simpa only [hm] using Nat.mod_add_div p D
  · rintro ⟨k,hk,rfl⟩
    constructor
    · calc
        p0 + D * k < D + D * k := Nat.add_lt_add_right hp0 _
        _ = D * (k + 1) := by ring
        _ ≤ D * radical D := Nat.mul_le_mul_left D hk
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp0]

theorem actualClasses_eq_lifts (D p0 : ℕ) (hD : 0 < D) (hp0 : p0 < D)
    (A B : ℤ) (a : ℕ → ℤ) (hB : IsUnit (B : ZMod D))
    (h0 : (D : ℤ) ∣ A + B * p0) :
    actualClasses D A B a =
      (allowedK D (actualN D A B p0) B a).image (fun k => p0 + D * k) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hi,ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,hk,hkp⟩ := (canonical_lift_iff D p0 p hD hp0).mp
      ⟨Finset.mem_range.mp hp, (integral_iff_base_mod D p0 hp0 A B hB h0 p).mp hi⟩
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, hkp⟩
    intro t ht
    have hh := ha t ht
    rw [← hkp, actualN_lift D hD] at hh
    exact hh
  · intro hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hk,ha⟩ := Finset.mem_filter.mp hk
    have hc := (canonical_lift_iff D p0 (p0 + D * k) hD hp0).mpr
      ⟨k, Finset.mem_range.mp hk, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hc.1, ?_, ?_⟩
    · exact (integral_iff_base_mod D p0 hp0 A B hB h0 _).mpr hc.2
    · intro t ht
      rw [actualN_lift D hD]
      exact ha t ht

theorem actualClasses_card (D : ℕ) (hD : 0 < D) (A B : ℤ) (a : ℕ → ℤ)
    (hB : IsUnit (B : ZMod D)) :
    (actualClasses D A B a).card = (radical D).totient := by
  rw [actualClasses_eq_lifts D (baseResidue D A B) hD (baseResidue_lt D hD A B)
    A B a hB (baseResidue_integral D hD A B hB)]
  rw [Finset.card_image_of_injective]
  · exact allowedK_card D (actualN D A B (baseResidue D A B)) B a hB
  · intro k l h
    exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)

theorem actualClasses_reduced (D : ℕ) (hD : 0 < D) (A B : ℤ) (a : ℕ → ℤ)
    (hA : IsUnit (A : ZMod D)) (hB : IsUnit (B : ZMod D))
    (p : ℕ) (hp : p ∈ actualClasses D A B a) :
    p < D * radical D ∧ Nat.Coprime p (D * radical D) := by
  have hrange := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  rw [actualClasses_eq_lifts D (baseResidue D A B) hD (baseResidue_lt D hD A B)
    A B a hB (baseResidue_integral D hD A B hB)] at hp
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨hrange, lift_coprime D _ k
    (base_coprime D _ A B hA (baseResidue_integral D hD A B hB))⟩


end ErdosUnitLifts
end
end Erdos970
end OAI
namespace OAI

namespace Erdos970


namespace ErdosStoppedTagSieve
open ErdosUnitLifts

lemma integral_mod_lift_iff (D : ℕ) (A B : ℤ) (p : ℕ) :
    (D:ℤ) ∣ A+B*(p%(D*radical D):ℕ) ↔ (D:ℤ) ∣ A+B*p := by
  have hp : ((p%(D*radical D):ℕ):ZMod D)=(p:ZMod D) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    exact Nat.mod_mod_of_dvd p (dvd_mul_right D (radical D))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [hp]

lemma actualN_mod_lift (D : ℕ) (hD : 0 < D) (A B : ℤ) (p t : ℕ)
    (ht : t∈D.primeFactors) :
    (actualN D A B (p%(D*radical D)):ZMod t)=(actualN D A B p:ZMod t) := by
  have he : p%(D*radical D)+D*(radical D*(p/(D*radical D)))=p := by
    simpa only [Nat.mul_assoc] using Nat.mod_add_div p (D*radical D)
  have hn := actualN_lift D hD A B (p%(D*radical D)) (radical D*(p/(D*radical D)))
  rw [he] at hn
  have htr : t∣radical D := Finset.dvd_prod_of_mem (fun t => t) ht
  have hz : (radical D:ZMod t)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr htr
  rw [hn]
  push_cast
  simp [hz]

theorem mem_actualClasses_mod_iff (D : ℕ) (hD : 0 < D) (A B : ℤ) (a : ℕ → ℤ) (p : ℕ) :
    p%(D*radical D)∈actualClasses D A B a ↔
      (D:ℤ)∣A+B*p ∧ ∀ t∈D.primeFactors,(actualN D A B p:ZMod t)≠a t := by
  have hQ : 0 < D*radical D := Nat.mul_pos hD (radical_pos D)
  simp only [actualClasses,Finset.mem_filter,Finset.mem_range,Nat.mod_lt p hQ,true_and,
    integral_mod_lift_iff]
  apply and_congr_right
  intro _h
  constructor <;> intro h t ht
  · simpa only [actualN_mod_lift D hD A B p t ht] using h t ht
  · simpa only [actualN_mod_lift D hD A B p t ht] using h t ht


end ErdosStoppedTagSieve
end Erdos970
end OAI
namespace OAI

namespace Erdos970


namespace ErdosStoppedTagSieve

open ErdosUnitLifts

lemma actualClasses_fraction_real (D : ℕ) (hD : 0 < D) (A B : ℤ) (a : ℕ → ℤ)
    (hB : IsUnit (B:ZMod D)) :
    ((actualClasses D A B a).card:ℝ)/((D*radical D).totient:ℝ)=1/(D:ℝ) := by
  rw [actualClasses_card D hD A B a hB,totient_lift_modulus D hD,Nat.cast_mul]
  have hd : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have ht : ((radical D).totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (radical_pos D)).ne'
  field_simp


end ErdosStoppedTagSieve
end Erdos970
end OAI

open OAI.Erdos970.ErdosUnitLifts OAI.Erdos970.ErdosStoppedTagSieve in
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro D A B a hD hA hB
  refine ⟨D * radical D, Nat.mul_pos hD (radical_pos D), ?_, ?_,
    actualClasses D A B (fun t => (a t : ℤ)), actualClasses_reduced D hD A B _ hA hB,
    actualClasses_fraction_real D hD A B _ hB, ?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul_left D (Nat.le_of_dvd hD (radical_dvd D))
  · intro t ht
    constructor
    · intro h
      rcases ht.dvd_mul.mp h with h | h
      · exact h
      · exact h.trans (radical_dvd D)
    · exact fun h => h.trans (dvd_mul_right D (radical D))
  · intro p
    simpa only [actualN, Int.cast_natCast] using
      mem_actualClasses_mod_iff D hD A B (fun t => (a t : ℤ)) p

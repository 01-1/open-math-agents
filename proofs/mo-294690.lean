import OMAStatements.S_mo_294690
import Mathlib

namespace OMA.S_mo_294690
variable {R : Type*} [CommRing R] {I H J : Ideal R}

private theorem cut (h : Maximal (fun K => ¬ I ≤ K) J) : coat I (I ⊓ J) := by
  refine ⟨lt_of_le_of_ne inf_le_left (fun e => h.1 (e ▸ (inf_le_right : I ⊓ J ≤ J))), ?_⟩
  intro K hK hk
  have hn : ¬ I ≤ J ⊔ K := by
    intro hi
    apply hk.not_ge
    intro x hx
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (hi hx)
    have hai : a ∈ I := by
      have he : a = x - b := by rw [← e]; abel
      rw [he]; exact I.sub_mem hx (hk.le hb)
    exact e ▸ K.add_mem (hK (show a ∈ I ⊓ J from ⟨hai, ha⟩)) hb
  exact le_antisymm (le_inf hk.le (le_trans le_sup_right (h.2 hn le_sup_left))) hK

private theorem extendCut (hc : coat I H) {A : Ideal R} (ha : H ≤ A) (hn : ¬ I ≤ A) :
    ∃ M : Ideal R, A ≤ M ∧ Maximal (fun K => ¬ I ≤ K) M := by
  obtain ⟨x, hx, hxH⟩ : ∃ x ∈ I, x ∉ H := SetLike.not_le_iff_exists.mp hc.1.not_ge
  have test (K : Ideal R) (hk : H ≤ K) : (¬ I ≤ K) ↔ x ∉ K := by
    refine ⟨fun n mem => ?_, fun n le => n (le hx)⟩
    have lt : I ⊓ K < I := lt_of_le_of_ne inf_le_left (fun e => n (e ▸ (inf_le_right : I ⊓ K ≤ K)))
    have eq := hc.2 _ (le_inf hc.1.le hk) lt
    exact hxH (eq ▸ (show x ∈ I ⊓ K from ⟨hx, mem⟩))
  let s : Set (Ideal R) := {K | H ≤ K ∧ x ∉ K}
  obtain ⟨M, ham, hm⟩ := zorn_le_nonempty₀ s (by
    intro c sub chain y hy
    refine ⟨sSup c, ⟨(sub hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
    intro mem
    obtain ⟨z,hz,hxz⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ chain.directedOn).mp mem
    exact (sub hz).2 hxz) A ⟨ha,(test A ha).mp hn⟩
  have hh := ha.trans ham
  exact ⟨M,ham,(test M hh).mpr hm.1.2,fun {K} nk mk => hm.2 ⟨hh.trans mk,(test K (hh.trans mk)).mp nk⟩ mk⟩

end OMA.S_mo_294690
open OMA.S_mo_294690

theorem OMA.solution : type_of% @OMA.S_mo_294690.main := by
  intro R _ I _
  constructor
  · rintro ⟨J,hJ,u⟩
    let H := I ⊓ J
    have hc : coat I H := cut hJ
    refine ⟨H,hc,?_,?_⟩
    · intro K hk
      obtain ⟨M,hm,hm'⟩ := extendCut hk (le_refl K) hk.1.not_ge
      rw [u M hm'] at hm
      exact (hk.2 H (le_inf hk.1.le hm) hc.1).symm
    · have t (a : R) : bad I H a ↔ a ∈ J := by
        constructor
        · intro hn
          obtain ⟨M,hm,hm'⟩ := extendCut hc le_sup_left hn
          rw [u M hm'] at hm
          exact (Ideal.span_singleton_le_iff_mem J).mp (le_sup_right.trans hm)
        · intro ha le
          exact hJ.1 (le.trans (sup_le inf_le_right ((Ideal.span_singleton_le_iff_mem J).mpr ha)))
      intro a b ha hb
      exact (t _).mpr (J.add_mem ((t _).mp ha) ((t _).mp hb))
  · rintro ⟨H,hc,hu,add⟩
    let B : Ideal R := { carrier := {a | bad I H a}, zero_mem' := by
                          simpa [bad] using hc.1.not_ge
                         add_mem' := fun {a b} => add a b
                         smul_mem' := by
                           intro r a ha hi
                           apply ha
                           apply hi.trans
                           apply sup_le_sup_left
                           apply (Ideal.span_singleton_le_iff_mem _).mpr
                           exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp)) }
    have nB : ¬ I ≤ B := by
      intro le
      obtain ⟨x,hx,hn⟩ := SetLike.not_le_iff_exists.mp hc.1.not_ge
      have badx : bad I H x := le hx
      have lt : I ⊓ (H ⊔ Ideal.span {x}) < I := lt_of_le_of_ne inf_le_left (fun e => badx (e ▸ (inf_le_right : I ⊓ (H ⊔ Ideal.span {x}) ≤ _)))
      have eq := hc.2 _ (le_inf hc.1.le le_sup_left) lt
      exact hn (eq ▸ (show x ∈ I ⊓ (H ⊔ Ideal.span {x}) from ⟨hx,(le_sup_right : Ideal.span {x} ≤ H ⊔ Ideal.span {x}) (Ideal.subset_span (by simp))⟩))
    have dom {K : Ideal R} (hk : H ≤ K) (nk : ¬ I ≤ K) : K ≤ B := by
      intro a ha h
      exact nk (h.trans (sup_le hk ((Ideal.span_singleton_le_iff_mem K).mpr ha)))
    have hb := dom (le_refl H) hc.1.not_ge
    refine ⟨B,⟨nB,fun {K} nk bk => dom (hb.trans bk) nk⟩,?_⟩
    intro J hj
    have e := hu _ (cut hj)
    have jb := dom (e ▸ (inf_le_right : I ⊓ J ≤ J)) hj.1
    exact le_antisymm jb (hj.2 nB jb)

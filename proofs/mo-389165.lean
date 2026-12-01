import OMAStatements.S_mo_389165
import Mathlib
open OMA.S_mo_389165

theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q hq φ hφ tr
  constructor
  · rintro ⟨ψ, _, h⟩ x y z
    rw [← h, ← h]; congr 1; simp only [map_mul q, mul_comm (q x) (q y)]
  intro h
  let I : Submodule ℂ A := { carrier := {x | φ x = 0 ∧ ∀ z, φ (x*z) = 0}
                             zero_mem' := by simp
                             add_mem' := by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩; exact ⟨by simp [hx,hy], fun z => by simp [add_mul,hx',hy']⟩
                             smul_mem' := by rintro c x ⟨hx,hx'⟩; exact ⟨by simp [hx], fun z => by simp [smul_mul_assoc,hx']⟩ }
  have hc : IsClosed (I : Set A) := by
    have e : (I : Set A) = {x | φ x = 0} ∩ ⋂ z : A, {x | φ (x*z) = 0} := by ext; simp [I]
    rw [e]; exact (isClosed_eq φ.continuous continuous_const).inter (isClosed_iInter fun z => isClosed_eq (φ.continuous.comp (continuous_id.mul continuous_const)) continuous_const)
  have hi : ∀ a x : A, x ∈ I → a*x ∈ I ∧ x*a ∈ I := by
    rintro a x ⟨_,hx⟩
    exact ⟨⟨by rw [tr]; exact hx _, fun z => by rw [h a x, mul_assoc]; exact hx _⟩, ⟨hx _, fun z => by rw [mul_assoc]; exact hx _⟩⟩
  have hk : ∀ a, q a = 0 → φ a = 0 := fun a ha => (hq.minimal I hc hi (fun x y => ⟨by simp [tr x y], fun z => by simp [sub_mul,h x y z]⟩) a ha).1
  choose s hs using hq.onto
  have eqv {x y : A} (e : q x = q y) : φ x = φ y := by
    have := hk (x-y) (by simp [e]); rwa [map_sub, sub_eq_zero] at this
  let f : B →ₗ[ℂ] ℂ := {
    toFun := fun b => φ (s b)
    map_add' := fun b c => by rw [← map_add]; apply eqv; simp [hs]
    map_smul' := fun c b => by change φ _ = c • φ _; rw [← map_smul]; apply eqv; simp [hs] }
  have fac (a : A) : f (q a) = φ a := eqv (hs _)
  have bound (b : B) : ‖f b‖ ≤ 1 * ‖b‖ := by
    rw [one_mul]; apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨a,ha,hb⟩ := hq.lift_norm b ε he
    calc ‖f b‖ = ‖φ a‖ := by rw [← ha, fac]
         _ ≤ ‖a‖ := by simpa [hφ.2] using φ.le_opNorm a
         _ ≤ _ := hb
  let ψ := f.mkContinuous 1 bound
  refine ⟨ψ, ⟨?_, le_antisymm (ψ.opNorm_le_bound (by norm_num) bound) ?_⟩, fac⟩
  · intro b; obtain ⟨a,rfl⟩ := hq.onto b
    rw [← map_star q, ← map_mul q]; change 0 ≤ (f _).re ∧ (f _).im = 0
    rw [fac]; exact hφ.1 a
  · rw [← hφ.2]; apply φ.opNorm_le_bound (norm_nonneg ψ); intro a
    rw [← fac]; exact (ψ.le_opNorm (q a)).trans (mul_le_mul_of_nonneg_left (hq.contract a) (norm_nonneg ψ))

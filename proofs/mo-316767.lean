import OMAStatements.S_mo_316767
import Mathlib
namespace Counter316767
abbrev X := Bool × ℕ
def t : TopologicalSpace X where
  IsOpen U := ∀ b n, (b,n) ∈ U → ∀ m, m ≤ n → (b,m) ∈ U
  isOpen_univ := by simp
  isOpen_inter := by intro U V h k b n hn m hm; exact ⟨h b n hn.1 m hm, k b n hn.2 m hm⟩
  isOpen_sUnion := by intro S h b n hn m hm; obtain ⟨U,hU,hu⟩ := hn; exact ⟨U,hU,h U hU b n hu m hm⟩
def side (b : Bool) : Set X := {x | x.1 = b}
def d (b : Bool) (n : ℕ) : TopologicalSpace X where
  IsOpen U := t.IsOpen U ∧ ((b,n) ∈ U → ¬ U ⊆ side b)
  isOpen_univ := by refine ⟨t.isOpen_univ, ?_⟩; intro _ h; have he : (!b) = b := h (show (!b,0) ∈ (Set.univ : Set X) by trivial); cases b <;> contradiction
  isOpen_inter := by
    intro U V h k
    refine ⟨t.isOpen_inter _ _ h.1 k.1, ?_⟩
    intro hn hs
    obtain ⟨⟨a,i⟩,hi,hai⟩ := Set.not_subset.mp (h.2 hn.1)
    obtain ⟨⟨e,j⟩,hj,hej⟩ := Set.not_subset.mp (k.2 hn.2)
    change a ≠ b at hai
    change e ≠ b at hej
    have eq : e = a := by cases a <;> cases e <;> cases b <;> simp_all
    subst e
    exact hai (hs (show (a,0) ∈ U ∩ V from ⟨h.1 a i hi _ (Nat.zero_le _), k.1 a j hj _ (Nat.zero_le _)⟩))
  isOpen_sUnion := by
    intro S h
    refine ⟨t.isOpen_sUnion _ (fun U hU => (h U hU).1), ?_⟩
    rintro ⟨U,hU,hu⟩ hs
    exact (h U hU).2 hu ((Set.subset_sUnion_of_mem hU).trans hs)

theorem conn (b n) : @ConnectedSpace X (d b n) := by
  letI := d b n
  refine { isPreconnected_univ := ?_, toNonempty := inferInstance }
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcover hdis
  have hd : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr (by simpa using hdis)
  have point := hcover (Set.mem_univ (b,n))
  have aux : ∀ A B : Set X, IsOpen A → IsOpen B → (b,n) ∈ A → Disjoint A B → B = ∅ := by
    intro A B hA hB hp hd
    obtain ⟨⟨a,i⟩,hi,ha⟩ := Set.not_subset.mp (hA.2 hp)
    change a ≠ b at ha
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨e,j⟩ hj
    have step : ∀ f k, (f,k) ∈ A → e = f → False := by
      intro f k hk eq; subst f
      exact Set.disjoint_left.mp hd (hA.1 e k hk _ (Nat.zero_le _)) (hB.1 e j hj _ (Nat.zero_le _))
    by_cases he : e = a
    · exact step a i hi he
    · apply step b n hp
      cases a <;> cases b <;> cases e <;> simp_all
  rcases point with hp|hp
  · left; have hzero := aux U V hU hV hp hd; subst V; simpa using hcover
  · right; have hzero := aux V U hV hU hp hd.symm; subst U; simpa using hcover
end Counter316767
open Counter316767
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316767.main) := by
  intro H
  obtain ⟨c,ht,hc,hmax⟩ := H X t
  letI := c
  letI := hc
  have bad : ∃ b n, ∀ U, c.IsOpen U → (b,n) ∈ U → ¬ U ⊆ side b := by
    by_contra! h
    have op (b) : IsOpen (side b) := by
      apply isOpen_iff_forall_mem_open.mpr
      rintro ⟨a,i⟩ (ha : a = b)
      subst a
      obtain ⟨U,hU,hi,hs⟩ := h b i
      exact ⟨U,hs,hU,hi⟩
    have cl : IsClopen (side true) := by
      refine ⟨isOpen_compl_iff.mp ?_,op _⟩
      have he : (side true)ᶜ = side false := by ext ⟨b,n⟩; cases b <;> simp [side]
      rw [he]; exact op _
    rcases isClopen_iff.mp cl with he|he
    · have hp : (true,0) ∈ side true := rfl
      rw [he] at hp; exact hp
    · have hp : (false,0) ∈ side true := he.symm ▸ Set.mem_univ _
      contradiction
  obtain ⟨b,n,hn⟩ := bad
  have eq' := hmax (d b (n+1)) (fun _ h => h.1) (fun U h => ⟨ht U h, fun hp => hn U h ((ht U h) b (n+1) hp n (Nat.le_succ _))⟩) (conn b (n+1))
  let U : Set X := {x | x.1 = b ∧ x.2 ≤ n}
  have hu : (d b (n+1)).IsOpen U := by
    constructor
    · intro a i hi j hj; exact ⟨hi.1,hj.trans hi.2⟩
    · intro hp; exact False.elim (Nat.not_succ_le_self _ hp.2)
  exact hn U (eq' ▸ hu) ⟨rfl,le_rfl⟩ (fun _ hp => hp.1)

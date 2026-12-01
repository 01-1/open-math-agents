import OMAStatements.S_mo_347709
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_347709.main := by
  intro p hp G iG fin pg A nA cA
  classical
  constructor
  · rintro ⟨H, inj, sur⟩
    let e : A × H → G := fun z => z.1.val * z.2.val
    change Function.Injective e at inj
    change Function.Surjective e at sur
    let s := Function.surjInv sur
    have hs (x : G) : e (s x) = x := Function.surjInv_eq sur x
    have se (z : A × H) : s (e z) = z := inj (hs _)
    refine ⟨fun x => (s x).1, ?_, ?_⟩
    · intro a
      have h := se (a,1)
      change s (a.val * 1) = _ at h
      simpa using congrArg Prod.fst h
    · intro x y
      let a := (s x).1
      let h := (s x).2
      let b := (s y).1
      let k := (s y).2
      have hx : a.val * h.val = x := hs x
      have hy : b.val * k.val = y := hs y
      let t : A := ⟨h.val * b.val * h.val⁻¹, nA.conj_mem _ b.property _⟩
      have he : e (a*t,h*k) = x*y := by
        rw [← hx, ← hy]; change (a.val * (h.val * b.val * h.val⁻¹)) * (h.val*k.val) = _; group
      have he' := se (a*t,h*k)
      rw [he] at he'
      change ((s (x*y)).1 : G) = x * b.val * x⁻¹ * a.val
      rw [he', ← hx]; change a.val * (h.val * b.val * h.val⁻¹) = _; group
  · rintro ⟨d, hd, hm⟩
    have hone : (d 1 : G) = 1 := congrArg Subtype.val (hd 1)
    let H : Subgroup G := { carrier := {x | (d x : G) = 1}, one_mem' := hone, mul_mem' := by intro x y hx hy; change (d x : G) = 1 at hx; change (d y : G) = 1 at hy; change (d (x*y) : G) = 1; simp [hm,hx,hy], inv_mem' := by
                              intro x hx
                              change (d x : G) = 1 at hx
                              have h := hm x⁻¹ x
                              simpa [hx, hone] using h.symm }
    have proj (a : A) (h : H) : d (a.val * h.val) = a := by
      have hh : (d h.val : G) = 1 := h.property
      apply Subtype.ext
      simp [hm,hh,hd]
    refine ⟨H, ?_, ?_⟩
    · rintro ⟨a,h⟩ ⟨b,k⟩ eq
      change a.val * h.val = b.val * k.val at eq
      have ab : a = b := (proj a h).symm.trans ((congrArg d eq).trans (proj b k))
      subst b
      have hk : h = k := Subtype.ext (mul_left_cancel eq)
      cases hk; rfl
    · intro x
      let a := d x
      have hh : a.val⁻¹ * x ∈ H := by
        change (d (a.val⁻¹ * x) : G) = 1
        have hi : d a.val⁻¹ = a⁻¹ := hd a⁻¹
        rw [hm, hi]; change a.val⁻¹ * a.val * _ * a.val⁻¹ = 1; simp
      exact ⟨(a,⟨_,hh⟩), by change a.val * (a.val⁻¹ * x) = x; simp⟩

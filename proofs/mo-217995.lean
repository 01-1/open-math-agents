import OMAStatements.S_mo_217995

/-!
The separate four-period question for MathOverflow 217995.
All interval endpoints are integers measured in units of 1/65536.
-/

namespace OMA.FourPeriod

private abbrev D : ℤ := 65536
private abbrev scale : ℝ := 65536

structure Box where
  lo : ℤ
  hi : ℤ
deriving Inhabited, Repr, DecidableEq

def Box.Holds (a : Box) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x*scale ∧ x*scale ≤ a.hi

private def ceilDiv (a b : ℤ) := -((-a)/b)
private def entire : Box := ⟨8192,131072⟩
private def one : Box := ⟨D,D⟩
private def zero : Box := ⟨0,0⟩
private def half : Box := ⟨32768,32768⟩
private def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
private def Box.sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
private def Box.meet (a b : Box) : Box := ⟨max a.lo b.lo,min a.hi b.hi⟩
private def Box.posPart (a : Box) : Box := ⟨max 0 a.lo,a.hi⟩
private def Box.bad (a : Box) : Bool := decide (a.hi < a.lo)
private def Box.mul (a b : Box) : Box :=
  let m := min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi))
  let M := max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))
  ⟨m/D, ceilDiv M D⟩
private def Box.inv (a : Box) : Box :=
  ⟨(D*D)/(max 1 a.hi),ceilDiv (D*D) (max 1 a.lo)⟩

private theorem one_ok : one.Holds 1 := by norm_num [one,Box.Holds]
private theorem zero_ok : zero.Holds 0 := by norm_num [zero,Box.Holds]
private theorem half_ok : half.Holds (1/2) := by norm_num [half,Box.Holds]
private theorem full_ok {x : ℝ} (hl : 1/8 ≤ x) (hu : x ≤ 2) : entire.Holds x := by
  constructor <;> norm_num [entire,scale] <;> linarith

private theorem Box.Holds.add {a b : Box} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.add b).Holds (x+y) := by
  obtain ⟨al,au⟩ := ha; obtain ⟨bl,bu⟩ := hb
  constructor <;> simp [Box.add] <;> linarith
private theorem Box.Holds.sub {a b : Box} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.sub b).Holds (x-y) := by
  obtain ⟨al,au⟩ := ha; obtain ⟨bl,bu⟩ := hb
  constructor <;> simp [Box.sub] <;> linarith
private theorem Box.Holds.meet {a b : Box} {x : ℝ} (ha : a.Holds x) (hb : b.Holds x) :
    (a.meet b).Holds x := by
  simpa [Box.Holds,Box.meet,max_le_iff,le_min_iff] using And.intro ⟨ha.1,hb.1⟩ ⟨ha.2,hb.2⟩
private theorem Box.Holds.posPart {a : Box} {x : ℝ} (ha : a.Holds x) (hx : 0 ≤ x) :
    a.posPart.Holds x := by
  exact ⟨by simp [Box.posPart]; exact ⟨by positivity,ha.1⟩,ha.2⟩
private theorem Box.Holds.not_bad {a : Box} {x : ℝ} (ha : a.Holds x) : a.bad = false := by
  have h : a.lo ≤ a.hi := by exact_mod_cast ha.1.trans ha.2
  simp [Box.bad,h.not_gt]

private theorem floor_mul (a b : ℤ) (hb : 0 < b) : (↑(a/b) : ℝ)*b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)
private theorem ceil_mul (a b : ℤ) (hb : 0 < b) : (a:ℝ) ≤ (ceilDiv a b : ℝ)*b := by
  have h := floor_mul (-a) b hb
  push_cast at h
  simp [ceilDiv]; linarith

private theorem linear_bounds {k l u x m M : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : m ≤ k*l ∧ k*l ≤ M) (hu : m ≤ k*u ∧ k*u ≤ M) : m ≤ k*x ∧ k*x ≤ M := by
  rcases le_total 0 k with hk | hk
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hx.1 hk),
      (mul_le_mul_of_nonneg_left hx.2 hk).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_left hx.2 hk),
      (mul_le_mul_of_nonpos_left hx.1 hk).trans hl.2⟩

private theorem Box.Holds.mul {a b : Box} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  let m := min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi))
  let M := max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))
  have bounds (i j : ℤ) (hi : i=a.lo ∨ i=a.hi) (hj : j=b.lo ∨ j=b.hi) :
      (m:ℝ) ≤ (i:ℝ)*j ∧ (i:ℝ)*j ≤ M := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      constructor <;> exact_mod_cast (by dsimp [m,M]; grind : _)
  have l := linear_bounds hb (bounds _ _ (Or.inl rfl) (Or.inl rfl)) (bounds _ _ (Or.inl rfl) (Or.inr rfl))
  have u := linear_bounds hb (bounds _ _ (Or.inr rfl) (Or.inl rfl)) (bounds _ _ (Or.inr rfl) (Or.inr rfl))
  have e := linear_bounds (k:=y*scale) ha (by simpa only [mul_comm (y*scale)] using l)
    (by simpa only [mul_comm (y*scale)] using u)
  have low := floor_mul m D (by decide)
  have high := ceil_mul M D (by decide)
  change (↑(m/D):ℝ) ≤ x*y*scale ∧ x*y*scale ≤ ↑(ceilDiv M D)
  norm_num only [Int.cast_ofNat] at low high
  constructor <;> linarith only [e.1,e.2,low,high]

private theorem Box.Holds.inv {a : Box} {x : ℝ} (ha : a.Holds x) (hx : 1 ≤ x*scale) :
    (a.inv).Holds x⁻¹ := by
  let l := max 1 a.lo
  let u := max 1 a.hi
  have hl : 0 < l := lt_of_lt_of_le (by decide : (0:ℤ)<1) (le_max_left _ _)
  have hu : 0 < u := lt_of_lt_of_le (by decide : (0:ℤ)<1) (le_max_left _ _)
  have bl : (l:ℝ) ≤ x*scale := by simpa [l] using max_le hx ha.1
  have bu : x*scale ≤ (u:ℝ) := ha.2.trans (by exact_mod_cast le_max_right (1:ℤ) a.hi)
  have low := floor_mul (D*D) u hu
  have high := ceil_mul (D*D) l hl
  change (↑((D*D)/u):ℝ)*u ≤ 4294967296 at low
  change (4294967296:ℝ) ≤ ↑(ceilDiv (D*D) l)*l at high
  have pos : 0 < x := by linarith
  have fl : 0 ≤ ((D*D)/u : ℤ) := Int.ediv_nonneg (by decide) hu.le
  have fl' : (0:ℝ) ≤ ↑((D*D)/u) := by exact_mod_cast fl
  have cl' : (0:ℝ) ≤ ↑(ceilDiv (D*D) l) := by
    have : (0:ℝ) < l := by exact_mod_cast hl
    by_contra! h
    linarith only [high,mul_nonpos_of_nonpos_of_nonneg h.le this.le]
  change ↑((D*D)/u) ≤ x⁻¹ * scale ∧ x⁻¹ * scale ≤ ↑(ceilDiv (D*D) l)
  rw [inv_mul_eq_div,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · nlinarith only [low,mul_le_mul_of_nonneg_left bu fl']
  · nlinarith only [high,mul_le_mul_of_nonneg_left bl cl']

private structure Quad (α : Type) where
  x : α
  y : α
  z : α
  w : α
  deriving Inhabited, DecidableEq

private def Quad.rot {α : Type} (q : Quad α) : Quad α := ⟨q.y,q.z,q.w,q.x⟩
private def Covers (q : Quad Box) (t : Quad ℝ) :=
  q.x.Holds t.x ∧ q.y.Holds t.y ∧ q.z.Holds t.z ∧ q.w.Holds t.w
private def Step (x y z : ℝ) :=
  x^2 < 2*y ∧ z = y^2/2 + (y-x^2/2)/y^3
private structure Orbit (t : Quad ℝ) : Prop where
  bx : 1/8 ≤ t.x
  by' : 1/8 ≤ t.y
  bz : 1/8 ≤ t.z
  bw : 1/8 ≤ t.w
  s₀ : Step t.x t.y t.z
  s₁ : Step t.y t.z t.w
  s₂ : Step t.z t.w t.x
  s₃ : Step t.w t.x t.y
  prod : t.x*t.y*t.z*t.w = 1

private theorem Orbit.rot {t : Quad ℝ} (h : Orbit t) : Orbit t.rot :=
  ⟨h.by',h.bz,h.bw,h.bx,h.s₁,h.s₂,h.s₃,h.s₀,by
    change t.y*t.z*t.w*t.x=1
    rw [← h.prod]; ring⟩

private theorem triple_low {a b c : ℝ} (ha : 1/8 ≤ a) (hb : 1/8 ≤ b) (hc : 1/8 ≤ c) :
    1 ≤ a*b*c*scale := by
  have h : (1/8:ℝ)*(1/8)*(1/8) ≤ a*b*c := by gcongr
  linarith

private def nextBox (x y : Box) : Box :=
  let yy := y.mul y
  let d := ((y.add y).sub (x.mul x)).posPart
  if d.bad then ⟨1,0⟩ else half.mul (yy.add (d.mul (yy.mul y).inv))

private theorem next_ok {a b : Box} {x y z : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (hl : 1/8 ≤ y) (hs : Step x y z) : (nextBox a b).Holds z := by
  have hd := ((hy.add hy).sub (hx.mul hx)).posPart (by nlinarith [hs.1] : 0 ≤ y+y-x*x)
  have hi := (((hy.mul hy).mul hy).inv (triple_low hl hl hl))
  simp only [nextBox,hd.not_bad,Bool.false_eq_true,↓reduceIte]
  convert half_ok.mul ((hy.mul hy).add (hd.mul hi)) using 1
  rw [hs.2]; ring

private def tight (b : Quad Box) : Quad Box :=
  let z := (b.z.meet (nextBox b.x b.y)).meet ((b.x.mul b.y).mul b.w).inv
  ⟨b.y,z,b.w,b.x⟩

private theorem tight_ok {b : Quad Box} {t : Quad ℝ} (h : Orbit t) (hb : Covers b t) :
    Covers (tight b) t.rot := by
  obtain ⟨hx,hy,hz,hw⟩ := hb
  refine ⟨hy,(hz.meet (next_ok hx hy h.by' h.s₀)).meet ?_,hw,hx⟩
  have hu : t.z = (t.x*t.y*t.w)⁻¹ := by
    rw [← one_div,eq_div_iff (by have := h.bx; have := h.by'; have := h.bw; positivity)]
    calc t.z*(t.x*t.y*t.w) = t.x*t.y*t.z*t.w := by ring
         _ = 1 := h.prod
  rw [hu]
  exact ((hx.mul hy).mul hw).inv (triple_low h.bx h.by' h.bw)

private def sweep (b : Quad Box) := tight (tight (tight (tight b)))
private theorem sweep_ok {b : Quad Box} {t : Quad ℝ} (h : Orbit t) (hb : Covers b t) :
    Covers (sweep b) t := tight_ok h.rot.rot.rot (tight_ok h.rot.rot (tight_ok h.rot (tight_ok h hb)))

private def coeffs (x y : Box) : Box × Box :=
  let v := y.inv
  let vv := v.mul v
  let vvv := v.mul vv
  let a := zero.sub ((x.add one).mul (half.mul vvv))
  let b := ((half.mul (y.add one)).sub ((y.add one).mul vv)).add
    (half.mul ((v.add vv).add vvv))
  (a,b)

private def matStep (m : Quad Box) (x y : Box) : Quad Box :=
  let c := coeffs x y
  ⟨m.z,m.w,(c.1.mul m.x).add (c.2.mul m.z),(c.1.mul m.y).add (c.2.mul m.w)⟩

private def Fits (m : Quad Box) (X Y x y : ℝ) :=
  ∃ t : Quad ℝ, Covers m t ∧
    x-1 = t.x*(X-1)+t.y*(Y-1) ∧ y-1 = t.z*(X-1)+t.w*(Y-1)

private theorem matStep_ok {X Y x y z : ℝ} {m : Quad Box} {ix iy : Box}
    (hm : Fits m X Y x y) (hx : ix.Holds x) (hy : iy.Holds y)
    (hl : 1/8 ≤ y) (hs : Step x y z) : Fits (matStep m ix iy) X Y y z := by
  let v := y⁻¹
  let vv := v*v
  let vvv := v*vv
  let a := 0-(x+1)*(1/2*vvv)
  let b := (1/2*(y+1)-(y+1)*vv)+1/2*(v+vv+vvv)
  have hv := hy.inv (by dsimp [scale]; linarith)
  have hvv := hv.mul hv
  have hvvv := hv.mul hvv
  have ha : (coeffs ix iy).1.Holds a := zero_ok.sub ((hx.add one_ok).mul (half_ok.mul hvvv))
  have hb : (coeffs ix iy).2.Holds b :=
    ((half_ok.mul (hy.add one_ok)).sub ((hy.add one_ok).mul hvv)).add
      (half_ok.mul ((hv.add hvv).add hvvv))
  have e : z-1 = a*(x-1)+b*(y-1) := by
    rw [hs.2]; dsimp [a,b,vvv,vv,v]
    field_simp [show y ≠ 0 by linarith]; ring
  obtain ⟨t,⟨m₁,m₂,m₃,m₄⟩,e₁,e₂⟩ := hm
  refine ⟨⟨t.z,t.w,a*t.x+b*t.z,a*t.y+b*t.w⟩,
    ⟨m₃,m₄,(ha.mul m₁).add (hb.mul m₃),(ha.mul m₂).add (hb.mul m₄)⟩,e₂,?_⟩
  change z-1 = (a*t.x+b*t.z)*(X-1)+(a*t.y+b*t.w)*(Y-1)
  rw [e,e₁,e₂]; ring

private def ident : Quad Box := ⟨one,zero,zero,one⟩
private theorem ident_ok (x y : ℝ) : Fits ident x y x y := by
  refine ⟨⟨1,0,0,1⟩,⟨one_ok,zero_ok,zero_ok,one_ok⟩,?_,?_⟩ <;> simp

private def fourMat (b : Quad Box) :=
  matStep (matStep (matStep (matStep ident b.x b.y) b.y b.z) b.z b.w) b.w b.x

private theorem fourMat_ok {b : Quad Box} {t : Quad ℝ} (h : Orbit t) (hb : Covers b t) :
    Fits (fourMat b) t.x t.y t.x t.y := by
  obtain ⟨hx,hy,hz,hw⟩ := hb
  exact matStep_ok (matStep_ok (matStep_ok (matStep_ok (ident_ok _ _) hx hy h.by' h.s₀)
    hy hz h.bz h.s₁) hz hw h.bw h.s₂) hw hx h.bx h.s₃

private def detMinusOne (m : Quad Box) :=
  ((m.x.sub one).mul (m.w.sub one)).sub (m.y.mul m.z)
private def separated (a : Box) : Bool := decide (0 < a.lo ∨ a.hi < 0)

private theorem det_ok {m : Quad Box} {x y : ℝ} (h : Fits m x y x y)
    (hs : separated (detMinusOne m) = true) : x=1 ∧ y=1 := by
  obtain ⟨t,⟨mx,my,mz,mw⟩,e₁,e₂⟩ := h
  have hd := ((mx.sub one_ok).mul (mw.sub one_ok)).sub (my.mul mz)
  have ne : (t.x-1)*(t.w-1)-t.y*t.z ≠ 0 := by
    intro e
    rw [e] at hd
    have lo := hd.1
    have hi := hd.2
    change ((detMinusOne m).lo:ℝ) ≤ 0*scale at lo
    change 0*scale ≤ ((detMinusOne m).hi:ℝ) at hi
    simp only [zero_mul] at lo hi
    have bad := of_decide_eq_true hs
    rcases bad with b | b
    · exact (not_lt_of_ge lo) (by exact_mod_cast b)
    · exact (not_lt_of_ge hi) (by exact_mod_cast b)
  have kx : ((t.x-1)*(t.w-1)-t.y*t.z)*(x-1) = 0 := by
    linear_combination -(t.w-1)*e₁+t.y*e₂
  have ky : ((t.x-1)*(t.w-1)-t.y*t.z)*(y-1) = 0 := by
    linear_combination t.z*e₁-(t.x-1)*e₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp kx).resolve_left ne),
    sub_eq_zero.mp ((mul_eq_zero.mp ky).resolve_left ne)⟩

private def splitLo (a : Box) : Box := ⟨a.lo,(a.lo+a.hi)/2⟩
private def splitHi (a : Box) : Box := ⟨(a.lo+a.hi)/2,a.hi⟩
private theorem split_ok {a : Box} {x : ℝ} (hx : a.Holds x) :
    (splitLo a).Holds x ∨ (splitHi a).Holds x := by
  rcases le_total (x*scale) (↑((a.lo+a.hi)/2) : ℝ) with h | h
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

private def fixed (t : Quad ℝ) := t.x=1 ∧ t.y=1 ∧ t.z=1 ∧ t.w=1
private theorem fixed_unrot {t : Quad ℝ} (h : fixed t.rot) : fixed t :=
  ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩

private def safe (b : Quad Box) := ∀ t, Orbit t → Covers b t → fixed t
private def near : Box := ⟨64512,66560⟩
private def narrow : Quad Box := ⟨near,near,near,near⟩
private def enclosed (b : Box) : Bool := decide (near.lo ≤ b.lo ∧ b.hi ≤ near.hi)
private theorem encloses {b : Box} {t : ℝ} (h : b.Holds t) (c : enclosed b=true) :
    near.Holds t := by
  obtain ⟨l,u⟩ := of_decide_eq_true c
  exact ⟨le_trans (by exact_mod_cast l) h.1,le_trans h.2 (by exact_mod_cast u)⟩

private theorem safeNear : safe narrow := by
  intro t h hb
  obtain ⟨x,y,z,w⟩ := hb
  let m₁ : Quad Box := ⟨⟨0,0⟩,⟨65536,65536⟩,⟨-69247,-62065⟩,⟨24004,41436⟩⟩
  let m₂ : Quad Box := ⟨⟨-69247,-62065⟩,⟨24004,41436⟩,⟨-43783,-22732⟩,⟨-60456,-35866⟩⟩
  let m₃ : Quad Box := ⟨⟨-43783,-22732⟩,⟨-60456,-35866⟩,⟨31094,64843⟩,⟨-82008,-35868⟩⟩
  let m₄ : Quad Box := ⟨⟨31094,64843⟩,⟨-82008,-35868⟩,⟨32916,87261⟩,⟨-17885,50743⟩⟩
  have e₁ : matStep ident near near = m₁ := by decide +kernel
  have e₂ : matStep m₁ near near = m₂ := by decide +kernel
  have e₃ : matStep m₂ near near = m₃ := by decide +kernel
  have e₄ : matStep m₃ near near = m₄ := by decide +kernel
  have e : fourMat narrow = m₄ := by
    change matStep (matStep (matStep (matStep ident near near) near near) near near) near near = m₄
    rw [e₁,e₂,e₃,e₄]
  have full := fourMat_ok h (show Covers narrow t from ⟨x,y,z,w⟩)
  rw [e] at full
  obtain ⟨hx,hy⟩ := det_ok full (by decide +kernel)
  have hz := h.s₀.2
  rw [hx,hy] at hz
  norm_num at hz
  have hw := h.s₁.2
  rw [hy,hz] at hw
  norm_num at hw
  exact ⟨hx,hy,hz,hw⟩

private def doneBox (b : Quad Box) := b.x.bad || b.y.bad || b.z.bad || b.w.bad ||
  (enclosed b.x && enclosed b.y && enclosed b.z && enclosed b.w)
private theorem done_ok {b : Quad Box} (c : doneBox b=true) : safe b := by
  intro t h hb
  obtain ⟨x,y,z,w⟩ := hb
  simp only [doneBox,x.not_bad,y.not_bad,z.not_bad,w.not_bad,Bool.false_or,Bool.and_eq_true] at c
  exact safeNear t h ⟨encloses x c.1.1.1,encloses y c.1.1.2,encloses z c.1.2,encloses w c.2⟩

private def shifted (b : Quad Box) (newZ : Box) : Quad Box := ⟨b.y,newZ,b.w,b.x⟩
private def traceOK (b : Quad Box) : List Box → Bool
  | [] => doneBox b
  | newZ::rest => decide ((tight b).y = newZ) && traceOK (shifted b newZ) rest
private theorem trace_ok (b : Quad Box) (steps : List Box) (c : traceOK b steps=true) : safe b := by
  induction steps generalizing b with
  | nil => exact done_ok c
  | cons z rest ih =>
    obtain ⟨e,tail⟩ := Bool.and_eq_true_iff.mp c
    have eq : (tight b).y=z := of_decide_eq_true e
    intro t h hb
    have next := tight_ok h hb
    have bounds : Covers (shifted b z) t.rot := ⟨next.1, eq ▸ next.2.1,next.2.2⟩
    exact fixed_unrot (ih _ tail t.rot h.rot bounds)

private def largest (t : Quad ℝ) := t.y ≤ t.x ∧ t.z ≤ t.x ∧ t.w ≤ t.x
private def startBox (x y : Box) : Quad Box :=
  ⟨x,⟨y.lo,min x.hi y.hi⟩,⟨entire.lo,x.hi⟩,⟨entire.lo,x.hi⟩⟩
private def rect (x y : Box) := ∀ t, Orbit t → largest t → x.Holds t.x → y.Holds t.y → fixed t
private theorem start_ok {x y : Box} (s : safe (startBox x y)) : rect x y := by
  intro t h hm hx hy
  have upper {u : ℝ} (hu : u≤t.x) : u*scale ≤ (x.hi:ℝ) :=
    (mul_le_mul_of_nonneg_right hu (by norm_num)).trans hx.2
  have low {u : ℝ} (hu : 1/8≤u) : (entire.lo:ℝ) ≤ u*scale := by
    norm_num [entire,scale]; linarith
  apply s t h
  exact ⟨hx,⟨hy.1,by change t.y*scale ≤ (↑(min x.hi y.hi):ℝ); rw [Int.cast_min,le_min_iff]; exact ⟨upper hm.1,hy.2⟩⟩,
    ⟨low h.bz,upper hm.2.1⟩,⟨low h.bw,upper hm.2.2⟩⟩

private theorem cutX {x y : Box} (a : rect (splitLo x) y) (b : rect (splitHi x) y) : rect x y := by
  intro t h hm hx hy
  rcases split_ok hx with l | u
  · exact a t h hm l hy
  · exact b t h hm u hy

private theorem cutY {x y : Box} (a : rect x (splitLo y)) (b : rect x (splitHi y)) : rect x y := by
  intro t h hm hx hy
  rcases split_ok hy with l | u
  · exact a t h hm hx l
  · exact b t h hm hx u

private inductive Tree where
  | leaf (steps : List Box)
  | cut (left right : Tree)
private def treeOK (x y : Box) (alongX : Bool) : Tree → Bool
  | .leaf steps => traceOK (startBox x y) steps
  | .cut l r => if alongX then treeOK (splitLo x) y false l && treeOK (splitHi x) y false r
    else treeOK x (splitLo y) true l && treeOK x (splitHi y) true r
private theorem tree_ok (x y : Box) (alongX : Bool) (tree : Tree) (h : treeOK x y alongX tree=true) :
    rect x y := by
  induction tree generalizing x y alongX with
  | leaf steps => exact start_ok (trace_ok _ _ h)
  | cut l r ih₁ ih₂ =>
    cases alongX <;> simp only [treeOK,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
    · exact cutY (ih₁ _ _ _ h.1) (ih₂ _ _ _ h.2)
    · exact cutX (ih₁ _ _ _ h.1) (ih₂ _ _ _ h.2)

private theorem cover1 : rect ⟨8192,38912⟩ ⟨8192,69632⟩ :=
  tree_ok ⟨8192,38912⟩ ⟨8192,69632⟩ false (.leaf [⟨313089,38912⟩]) (by decide +kernel)

private theorem cover2 : rect ⟨38912,69632⟩ ⟨8192,38912⟩ :=
  tree_ok ⟨38912,69632⟩ ⟨8192,38912⟩ true (.leaf [⟨97772,69632⟩]) (by decide +kernel)

private theorem cover3 : rect ⟨38912,54272⟩ ⟨38912,69632⟩ :=
  tree_ok ⟨38912,54272⟩ ⟨38912,69632⟩ false (.leaf [⟨115394,54272⟩]) (by decide +kernel)

private theorem cover4 : rect ⟨54272,69632⟩ ⟨38912,54272⟩ :=
  tree_ok ⟨54272,69632⟩ ⟨38912,54272⟩ true (.leaf [⟨70101,69632⟩]) (by decide +kernel)

private theorem cover5 : rect ⟨54272,61952⟩ ⟨54272,69632⟩ :=
  tree_ok ⟨54272,61952⟩ ⟨54272,69632⟩ false (.leaf [⟨77579,61952⟩]) (by decide +kernel)

private theorem cover6 : rect ⟨61952,69632⟩ ⟨54272,61952⟩ :=
  tree_ok ⟨61952,69632⟩ ⟨54272,61952⟩ true (.cut (.leaf [⟨68788,65792⟩]) (.cut (.leaf [⟨65469,69632⟩,⟨65802,69632⟩,⟨65792,69632⟩,⟨57034,58112⟩,⟨65469,63829⟩]) (.cut (.leaf [⟨64942,67712⟩,⟨64942,67712⟩,⟨65792,67712⟩,⟨60959,61952⟩,⟨64942,65228⟩,⟨68343,67712⟩]) (.cut (.leaf [⟨63374,63429⟩,⟨70214,69632⟩]) (.cut (.leaf [⟨63138,64375⟩,⟨67353,68672⟩,⟨67712,68672⟩,⟨62560,61952⟩]) (.leaf [⟨61411,63075⟩,⟨67794,69632⟩,⟨68672,69632⟩,⟨62390,61952⟩])))))) (by decide +kernel)

private theorem cover7 : rect ⟨61952,65792⟩ ⟨61952,69632⟩ :=
  tree_ok ⟨61952,65792⟩ ⟨61952,69632⟩ false (.leaf [⟨64772,65792⟩,⟨64772,65792⟩,⟨64772,65792⟩,⟨64772,65792⟩]) (by decide +kernel)

private theorem cover8 : rect ⟨65792,67712⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨65792,67712⟩ ⟨61952,63872⟩ true (.cut (.cut (.leaf [⟨65804,65579⟩]) (.cut (.leaf [⟨65756,65997⟩,⟨66897,66272⟩]) (.leaf [⟨64814,65451⟩,⟨66102,66752⟩,⟨66272,66752⟩,⟨64051,63872⟩]))) (.cut (.leaf [⟨63951,64430⟩,⟨67208,67712⟩,⟨67208,67712⟩,⟨63679,62912⟩]) (.cut (.leaf [⟨63893,64900⟩,⟨66188,67232⟩,⟨66752,67232⟩,⟨63880,63872⟩]) (.leaf [⟨62989,64346⟩,⟨66284,67712⟩,⟨67232,67712⟩,⟨63725,63872⟩,⟨62989,63090⟩,⟨67604,66532⟩])))) (by decide +kernel)

private theorem cover9 : rect ⟨65792,66272⟩ ⟨63872,64832⟩ :=
  tree_ok ⟨65792,66272⟩ ⟨63872,64832⟩ false (.cut (.leaf [⟨65267,65436⟩,⟨66325,66272⟩]) (.cut (.leaf [⟨65255,65665⟩,⟨65620,66032⟩,⟨65792,66032⟩,⟨64822,64832⟩]) (.leaf [⟨64782,65410⟩,⟨65637,66272⟩,⟨66032,66272⟩,⟨64716,64832⟩]))) (by decide +kernel)

private theorem cover10 : rect ⟨66272,66752⟩ ⟨63872,64352⟩ :=
  tree_ok ⟨66272,66752⟩ ⟨63872,64352⟩ true (.leaf [⟨64330,64914⟩,⟨66152,66752⟩,⟨66272,66752⟩,⟨64051,64352⟩,⟨64330,64636⟩,⟨66437,66752⟩,⟨66437,66752⟩,⟨64375,64352⟩]) (by decide +kernel)

private theorem cover11 : rect ⟨66272,66752⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨66272,66752⟩ ⟨64352,64832⟩ true (.cut (.cut (.leaf [⟨64555,64664⟩,⟨66400,66503⟩,⟨66651,66512⟩]) (.cut (.leaf [⟨64550,64787⟩,⟨66147,66392⟩]) (.leaf [⟨64317,64660⟩,⟨66158,66512⟩,⟨66392,66512⟩,⟨64853,64832⟩]))) (.cut (.leaf [⟨64092,64407⟩,⟨66425,66732⟩,⟨66601,66752⟩,⟨64716,64592⟩]) (.cut (.leaf [⟨64084,64533⟩,⟨66170,66632⟩,⟨66512,66632⟩,⟨64804,64832⟩,⟨64084,64215⟩,⟨66496,65874⟩]) (.leaf [⟨63855,64405⟩,⟨66181,66752⟩,⟨66632,66752⟩,⟨64757,64832⟩,⟨63855,64159⟩,⟨66436,66180⟩])))) (by decide +kernel)

private theorem cover12 : rect ⟨66272,66752⟩ ⟨63872,64832⟩ :=
  cutY cover10 cover11

private theorem cover13 : rect ⟨65792,66752⟩ ⟨63872,64832⟩ :=
  cutX cover9 cover12

private theorem cover14 : rect ⟨65792,66032⟩ ⟨64832,65312⟩ :=
  tree_ok ⟨65792,66032⟩ ⟨64832,65312⟩ false (.leaf [⟨64774,65896⟩,⟨64909,66032⟩]) (by decide +kernel)

private theorem cover15 : rect ⟨66032,66272⟩ ⟨64832,65072⟩ :=
  tree_ok ⟨66032,66272⟩ ⟨64832,65072⟩ true (.leaf [⟨64545,65161⟩,⟨65645,66272⟩]) (by decide +kernel)

private theorem cover16 : rect ⟨66032,66152⟩ ⟨65072,65312⟩ :=
  tree_ok ⟨66032,66152⟩ ⟨65072,65312⟩ false (.leaf [⟨64541,65282⟩,⟨65401,66152⟩]) (by decide +kernel)

private theorem cover17 : rect ⟨66152,66272⟩ ⟨65072,65192⟩ :=
  tree_ok ⟨66152,66272⟩ ⟨65072,65192⟩ true (.cut (.leaf [⟨64542,64917⟩,⟨65829,66212⟩]) (.cut (.leaf [⟨64485,64734⟩,⟨66017,66013⟩]) (.leaf [⟨64491,64766⟩,⟨65923,66006⟩,⟨66356,66272⟩]))) (by decide +kernel)

private theorem cover18 : rect ⟨66152,66272⟩ ⟨65192,65312⟩ :=
  tree_ok ⟨66152,66272⟩ ⟨65192,65312⟩ true (.cut (.cut (.leaf [⟨64584,64859⟩,⟨65828,65986⟩]) (.leaf [⟨64616,64890⟩,⟨65735,65937⟩])) (.cut (.leaf [⟨64522,64798⟩,⟨65830,65960⟩]) (.leaf [⟨64554,64829⟩,⟨65738,65909⟩]))) (by decide +kernel)

private theorem cover19 : rect ⟨66152,66272⟩ ⟨65072,65312⟩ :=
  cutY cover17 cover18

private theorem cover20 : rect ⟨66032,66272⟩ ⟨65072,65312⟩ :=
  cutX cover16 cover19

private theorem cover21 : rect ⟨66032,66272⟩ ⟨64832,65312⟩ :=
  cutY cover15 cover20

private theorem cover22 : rect ⟨65792,66272⟩ ⟨64832,65312⟩ :=
  cutX cover14 cover21

private theorem cover23 : rect ⟨65792,66032⟩ ⟨65312,65792⟩ :=
  tree_ok ⟨65792,66032⟩ ⟨65312,65792⟩ false (.cut (.leaf [⟨64565,65649⟩,⟨64914,66032⟩]) (.leaf [⟨64693,65769⟩,⟨64560,66032⟩])) (by decide +kernel)

private theorem cover24 : rect ⟨66032,66272⟩ ⟨65312,65552⟩ :=
  tree_ok ⟨66032,66272⟩ ⟨65312,65552⟩ true (.cut (.cut (.leaf [⟨64620,65164⟩,⟨65399,66152⟩]) (.leaf [⟨64684,65226⟩,⟨65217,66007⟩])) (.cut (.cut (.leaf [⟨64559,65042⟩,⟨65463,66136⟩]) (.cut (.leaf [⟨64586,64860⟩,⟨65647,65860⟩]) (.leaf [⟨64618,64892⟩,⟨65554,65813⟩]))) (.leaf [⟨64563,65105⟩,⟨65220,66011⟩]))) (by decide +kernel)

private theorem cover25 : rect ⟨66032,66272⟩ ⟨65552,65792⟩ :=
  tree_ok ⟨66032,66272⟩ ⟨65552,65792⟩ true (.cut (.leaf [⟨64574,65528⟩,⟨64680,65999⟩]) (.cut (.leaf [⟨64628,65167⟩,⟨65038,65824⟩]) (.leaf [⟨64692,65230⟩,⟨64858,65638⟩]))) (by decide +kernel)

private theorem cover26 : rect ⟨66032,66272⟩ ⟨65312,65792⟩ :=
  cutY cover24 cover25

private theorem cover27 : rect ⟨65792,66272⟩ ⟨65312,65792⟩ :=
  cutX cover23 cover26

private theorem cover28 : rect ⟨65792,66272⟩ ⟨64832,65792⟩ :=
  cutY cover22 cover27

private theorem cover29 : rect ⟨66272,66512⟩ ⟨64832,65072⟩ :=
  tree_ok ⟨66272,66512⟩ ⟨64832,65072⟩ true (.cut (.cut (.leaf [⟨64429,64667⟩,⟨66148,66215⟩,⟨66581,66392⟩]) (.cut (.leaf [⟨64428,64730⟩,⟨66022,66220⟩,⟨66272,66332⟩,⟨65156,65072⟩]) (.leaf [⟨64311,64668⟩,⟨66025,66281⟩,⟨66332,66392⟩,⟨65129,65072⟩]))) (.cut (.leaf [⟨64197,64542⟩,⟨66157,66332⟩,⟨66543,66512⟩]) (.cut (.leaf [⟨64195,64605⟩,⟨66030,66338⟩,⟨66392,66452⟩,⟨65107,65072⟩]) (.leaf [⟨64079,64543⟩,⟨66033,66398⟩,⟨66452,66512⟩,⟨65081,65072⟩])))) (by decide +kernel)

private theorem cover30 : rect ⟨66272,66392⟩ ⟨65072,65192⟩ :=
  tree_ok ⟨66272,66392⟩ ⟨65072,65192⟩ true (.cut (.cut (.leaf [⟨64397,64672⟩,⟨66020,66026⟩,⟨66608,66332⟩]) (.leaf [⟨64429,64704⟩,⟨65927,65977⟩,⟨66468,66332⟩])) (.cut (.leaf [⟨64335,64610⟩,⟨66024,65998⟩]) (.leaf [⟨64367,64642⟩,⟨65931,65950⟩,⟨66576,66392⟩]))) (by decide +kernel)

private theorem cover31 : rect ⟨66272,66392⟩ ⟨65192,65312⟩ :=
  tree_ok ⟨66272,66392⟩ ⟨65192,65312⟩ true (.cut (.cut (.leaf [⟨64461,64736⟩,⟨65834,65930⟩,⟨66323,66332⟩,⟨65539,65252⟩]) (.leaf [⟨64493,64767⟩,⟨65742,65880⟩,⟨66272,66332⟩,⟨65487,65312⟩])) (.cut (.leaf [⟨64399,64674⟩,⟨65837,65901⟩,⟨66432,66392⟩]) (.leaf [⟨64432,64706⟩,⟨65744,65851⟩,⟨66332,66392⟩,⟨65546,65312⟩]))) (by decide +kernel)

private theorem cover32 : rect ⟨66272,66392⟩ ⟨65072,65312⟩ :=
  cutY cover30 cover31

private theorem cover33 : rect ⟨66392,66512⟩ ⟨65072,65312⟩ :=
  tree_ok ⟨66392,66512⟩ ⟨65072,65312⟩ false (.cut (.cut (.cut (.leaf [⟨64274,64548⟩,⟨66027,65968⟩]) (.leaf [⟨64306,64580⟩,⟨65934,65919⟩])) (.leaf [⟨64123,64607⟩,⟨65847,66331⟩,⟨66452,66512⟩,⟨65146,65192⟩,⟨64272,64498⟩,⟨65958,65791⟩])) (.cut (.cut (.leaf [⟨64338,64612⟩,⟨65840,65871⟩,⟨66544,66452⟩]) (.leaf [⟨64371,64644⟩,⟨65747,65821⟩,⟨66404,66452⟩,⟨65630,65312⟩])) (.leaf [⟨64188,64671⟩,⟨65662,66232⟩,⟨66452,66512⟩,⟨65242,65312⟩,⟨64289,64597⟩,⟨65736,65865⟩,⟨66452,66512⟩,⟨65596,65312⟩]))) (by decide +kernel)

private theorem cover34 : rect ⟨66272,66512⟩ ⟨65072,65312⟩ :=
  cutX cover32 cover33

private theorem cover35 : rect ⟨66272,66512⟩ ⟨64832,65312⟩ :=
  cutY cover29 cover34

private theorem cover36 : rect ⟨66512,66752⟩ ⟨64832,65072⟩ :=
  tree_ok ⟨66512,66752⟩ ⟨64832,65072⟩ true (.cut (.cut (.leaf [⟨63966,64416⟩,⟨66168,66449⟩,⟨66512,66632⟩,⟨64981,64952⟩]) (.cut (.leaf [⟨63995,64481⟩,⟨66037,66407⟩,⟨66512,66572⟩,⟨65106,65072⟩]) (.leaf [⟨63933,64418⟩,⟨66043,66378⟩,⟨66572,66632⟩,⟨65168,65072⟩]))) (.cut (.leaf [⟨63742,64290⟩,⟨66177,66556⟩,⟨66632,66752⟩,⟨64946,64952⟩,⟨63972,64122⟩,⟨66351,65713⟩]) (.leaf [⟨63809,64355⟩,⟨65989,66451⟩,⟨66632,66752⟩,⟨65047,65072⟩,⟨64000,64215⟩,⟨66132,65751⟩]))) (by decide +kernel)

private theorem cover37 : rect ⟨66512,66752⟩ ⟨65072,65312⟩ :=
  tree_ok ⟨66512,66752⟩ ⟨65072,65312⟩ true (.cut (.cut (.cut (.leaf [⟨64062,64544⟩,⟨65852,66301⟩,⟨66512,66572⟩,⟨65209,65192⟩]) (.leaf [⟨64000,64482⟩,⟨65856,66272⟩,⟨66572,66632⟩,⟨65270,65192⟩])) (.cut (.leaf [⟨64127,64609⟩,⟨65665,66202⟩,⟨66512,66572⟩,⟨65304,65312⟩,⟨64351,64445⟩,⟨65832,65392⟩]) (.leaf [⟨64065,64547⟩,⟨65669,66174⟩,⟨66572,66632⟩,⟨65364,65312⟩]))) (.cut (.leaf [⟨63876,64420⟩,⟨65801,66347⟩,⟨66632,66752⟩,⟨65146,65192⟩,⟨64024,64311⟩,⟨65912,65804⟩]) (.leaf [⟨63942,64485⟩,⟨65614,66245⟩,⟨66632,66752⟩,⟨65244,65312⟩,⟨64046,64409⟩,⟨65691,65866⟩,⟨66632,66752⟩,⟨65605,65312⟩]))) (by decide +kernel)

private theorem cover38 : rect ⟨66512,66752⟩ ⟨64832,65312⟩ :=
  cutY cover36 cover37

private theorem cover39 : rect ⟨66272,66752⟩ ⟨64832,65312⟩ :=
  cutX cover35 cover38

private theorem cover40 : rect ⟨66272,66392⟩ ⟨65312,65432⟩ :=
  tree_ok ⟨66272,66392⟩ ⟨65312,65432⟩ true (.cut (.cut (.leaf [⟨64525,64799⟩,⟨65649,65832⟩]) (.leaf [⟨64557,64831⟩,⟨65556,65784⟩])) (.cut (.leaf [⟨64464,64738⟩,⟨65652,65803⟩,⟨66332,66392⟩,⟨65592,65372⟩]) (.leaf [⟨64496,64770⟩,⟨65559,65755⟩,⟨66332,66392⟩,⟨65638,65432⟩]))) (by decide +kernel)

private theorem cover41 : rect ⟨66272,66392⟩ ⟨65432,65552⟩ :=
  tree_ok ⟨66272,66392⟩ ⟨65432,65552⟩ true (.cut (.cut (.leaf [⟨64590,64862⟩,⟨65465,65732⟩]) (.leaf [⟨64622,64894⟩,⟨65373,65685⟩])) (.cut (.leaf [⟨64529,64801⟩,⟨65468,65704⟩]) (.leaf [⟨64561,64833⟩,⟨65375,65656⟩]))) (by decide +kernel)

private theorem cover42 : rect ⟨66272,66392⟩ ⟨65312,65552⟩ :=
  cutY cover40 cover41

private theorem cover43 : rect ⟨66392,66512⟩ ⟨65312,65552⟩ :=
  tree_ok ⟨66392,66512⟩ ⟨65312,65552⟩ false (.cut (.cut (.cut (.leaf [⟨64403,64676⟩,⟨65655,65773⟩,⟨66392,66452⟩,⟨65653,65372⟩]) (.leaf [⟨64435,64708⟩,⟨65562,65725⟩,⟨66392,66452⟩,⟨65699,65432⟩])) (.leaf [⟨64254,64735⟩,⟨65476,66130⟩,⟨66452,66512⟩,⟨65341,65432⟩,⟨64312,64693⟩,⟨65519,65921⟩,⟨66452,66512⟩,⟨65542,65432⟩])) (.cut (.leaf [⟨64381,64860⟩,⟨65289,65958⟩,⟨66392,66452⟩,⟨65475,65552⟩,⟨64467,64797⟩,⟨65353,65748⟩,⟨66392,66452⟩,⟨65677,65552⟩]) (.leaf [⟨64320,64800⟩,⟨65290,65961⟩,⟨66452,66512⟩,⟨65504,65552⟩,⟨64464,64694⟩,⟨65398,65512⟩,⟨66452,66512⟩,⟨65934,65552⟩]))) (by decide +kernel)

private theorem cover44 : rect ⟨66272,66512⟩ ⟨65312,65552⟩ :=
  cutX cover42 cover43

private theorem cover45 : rect ⟨66272,66392⟩ ⟨65552,65792⟩ :=
  tree_ok ⟨66272,66392⟩ ⟨65552,65792⟩ false (.cut (.cut (.leaf [⟨64567,65046⟩,⟨65101,65766⟩]) (.leaf [⟨64507,64985⟩,⟨65103,65768⟩,⟨66332,66392⟩,⟨65626,65672⟩,⟨64654,64877⟩])) (.leaf [⟨64572,65109⟩,⟨64861,65642⟩])) (by decide +kernel)

private theorem cover46 : rect ⟨66392,66512⟩ ⟨65552,65792⟩ :=
  tree_ok ⟨66392,66512⟩ ⟨65552,65792⟩ false (.cut (.cut (.leaf [⟨64447,64925⟩,⟨65104,65770⟩,⟨66392,66452⟩,⟨65656,65672⟩,⟨64654,64772⟩]) (.leaf [⟨64386,64864⟩,⟨65106,65772⟩,⟨66452,66512⟩,⟨65686,65672⟩])) (.cut (.leaf [⟨64512,64989⟩,⟨64922,65584⟩]) (.leaf [⟨64452,64929⟩,⟨64923,65586⟩,⟨66452,66512⟩,⟨65863,65792⟩]))) (by decide +kernel)

private theorem cover47 : rect ⟨66272,66512⟩ ⟨65552,65792⟩ :=
  cutX cover45 cover46

private theorem cover48 : rect ⟨66272,66512⟩ ⟨65312,65792⟩ :=
  cutY cover44 cover47

private theorem cover49 : rect ⟨66512,66632⟩ ⟨65312,65552⟩ :=
  tree_ok ⟨66512,66632⟩ ⟨65312,65552⟩ false (.cut (.cut (.leaf [⟨64192,64674⟩,⟨65479,66104⟩,⟨66512,66572⟩,⟨65398,65432⟩,⟨64365,64548⟩,⟨65607,65481⟩]) (.leaf [⟨64131,64612⟩,⟨65483,66074⟩,⟨66572,66632⟩,⟨65460,65432⟩])) (.cut (.leaf [⟨64259,64738⟩,⟨65294,65963⟩,⟨66512,66572⟩,⟨65534,65552⟩,⟨64463,64589⟩,⟨65445,65268⟩]) (.leaf [⟨64198,64677⟩,⟨65297,65966⟩,⟨66572,66632⟩,⟨65564,65552⟩]))) (by decide +kernel)

private theorem cover50 : rect ⟨66632,66752⟩ ⟨65312,65552⟩ :=
  tree_ok ⟨66632,66752⟩ ⟨65312,65552⟩ false (.cut (.leaf [⟨64009,64550⟩,⟨65428,66143⟩,⟨66632,66752⟩,⟨65341,65432⟩,⟨64067,64508⟩,⟨65470,65932⟩,⟨66632,66752⟩,⟨65543,65432⟩]) (.cut (.leaf [⟨64137,64616⟩,⟨65299,65944⟩,⟨66632,66692⟩,⟨65616,65552⟩]) (.leaf [⟨64076,64554⟩,⟨65303,65915⟩,⟨66692,66752⟩,⟨65676,65552⟩]))) (by decide +kernel)

private theorem cover51 : rect ⟨66512,66752⟩ ⟨65312,65552⟩ :=
  cutX cover49 cover50

private theorem cover52 : rect ⟨66512,66752⟩ ⟨65552,65792⟩ :=
  tree_ok ⟨66512,66752⟩ ⟨65552,65792⟩ true (.cut (.cut (.cut (.leaf [⟨64325,64803⟩,⟨65109,65775⟩,⟨66512,66572⟩,⟨65714,65672⟩]) (.leaf [⟨64265,64742⟩,⟨65112,65777⟩,⟨66572,66632⟩,⟨65744,65672⟩])) (.leaf [⟨64331,64868⟩,⟨64866,65649⟩,⟨66512,66632⟩,⟨65748,65792⟩,⟨64482,64758⟩,⟨64977,65359⟩,⟨66512,66632⟩,⟨66024,65792⟩])) (.cut (.leaf [⟨64144,64681⟩,⟨65056,65843⟩,⟨66632,66752⟩,⟨65627,65672⟩,⟨64293,64573⟩,⟨65165,65403⟩,⟨66632,66752⟩,⟨66044,65672⟩]) (.leaf [⟨64211,64747⟩,⟨64871,65653⟩,⟨66632,66752⟩,⟨65807,65792⟩]))) (by decide +kernel)

private theorem cover53 : rect ⟨66512,66752⟩ ⟨65312,65792⟩ :=
  cutY cover51 cover52

private theorem cover54 : rect ⟨66272,66752⟩ ⟨65312,65792⟩ :=
  cutX cover48 cover53

private theorem cover55 : rect ⟨66272,66752⟩ ⟨64832,65792⟩ :=
  cutY cover39 cover54

private theorem cover56 : rect ⟨65792,66752⟩ ⟨64832,65792⟩ :=
  cutX cover28 cover55

private theorem cover57 : rect ⟨65792,66752⟩ ⟨63872,65792⟩ :=
  cutY cover13 cover56

private theorem cover58 : rect ⟨66752,67232⟩ ⟨63872,64352⟩ :=
  tree_ok ⟨66752,67232⟩ ⟨63872,64352⟩ true (.cut (.leaf [⟨63871,64388⟩,⟨66454,66992⟩,⟨66752,66992⟩,⟨64431,64352⟩]) (.leaf [⟨63415,64123⟩,⟨66490,67232⟩,⟨66992,67232⟩,⟨64347,64352⟩,⟨63415,63408⟩])) (by decide +kernel)

private theorem cover59 : rect ⟨66752,66992⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨66752,66992⟩ ⟨64352,64832⟩ false (.cut (.leaf [⟨63633,64149⟩,⟨66454,66961⟩,⟨66752,66992⟩,⟨64461,64592⟩,⟨63663,63986⟩,⟨66622,66457⟩]) (.cut (.leaf [⟨63626,64278⟩,⟨66193,66872⟩,⟨66752,66872⟩,⟨64710,64832⟩,⟨63626,64102⟩,⟨66375,66490⟩,⟨67150,66872⟩]) (.leaf [⟨63398,64150⟩,⟨66207,66992⟩,⟨66872,66992⟩,⟨64666,64832⟩,⟨63398,64040⟩,⟨66320,66789⟩,⟨66872,66992⟩,⟨64860,64832⟩]))) (by decide +kernel)

private theorem cover60 : rect ⟨66992,67232⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨66992,67232⟩ ⟨64352,64832⟩ false (.cut (.cut (.leaf [⟨63406,63891⟩,⟨66603,66807⟩,⟨67316,67112⟩]) (.leaf [⟨63180,63761⟩,⟨66619,66920⟩,⟨67296,67232⟩])) (.cut (.cut (.leaf [⟨63288,63778⟩,⟨66596,66509⟩]) (.leaf [⟨63296,63845⟩,⟨66404,66504⟩,⟨67426,67112⟩])) (.cut (.leaf [⟨63100,63650⟩,⟨66612,66560⟩]) (.leaf [⟨63169,63718⟩,⟨66417,66453⟩,⟨67648,67232⟩])))) (by decide +kernel)

private theorem cover61 : rect ⟨66752,67232⟩ ⟨64352,64832⟩ :=
  cutX cover59 cover60

private theorem cover62 : rect ⟨66752,67232⟩ ⟨63872,64832⟩ :=
  cutY cover58 cover61

private theorem cover63 : rect ⟨67232,67712⟩ ⟨63872,64352⟩ :=
  tree_ok ⟨67232,67712⟩ ⟨63872,64352⟩ true (.cut (.leaf [⟨62964,63858⟩,⟨66528,67472⟩,⟨67232,67472⟩,⟨64265,64352⟩,⟨62964,63270⟩,⟨67147,66358⟩]) (.leaf [⟨62520,63591⟩,⟨66571,67712⟩,⟨67472,67712⟩,⟨64190,64352⟩,⟨62520,63119⟩,⟨67070,66891⟩])) (by decide +kernel)

private theorem cover64 : rect ⟨67232,67472⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨67232,67472⟩ ⟨64352,64832⟩ false (.cut (.cut (.leaf [⟨62955,63631⟩,⟨66637,67033⟩,⟨67281,67352⟩,⟨64935,64592⟩]) (.leaf [⟨62731,63501⟩,⟨66654,67147⟩,⟨67352,67472⟩,⟨64805,64592⟩])) (.cut (.cut (.leaf [⟨62972,63522⟩,⟨66626,66509⟩]) (.leaf [⟨63041,63590⟩,⟨66433,66401⟩])) (.leaf [⟨62671,63637⟩,⟨66266,67269⟩,⟨67352,67472⟩,⟨64690,64832⟩,⟨62869,63494⟩,⟨66415,66517⟩,⟨67754,67472⟩]))) (by decide +kernel)

private theorem cover65 : rect ⟨67472,67712⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨67472,67712⟩ ⟨64352,64832⟩ false (.cut (.cut (.leaf [⟨62509,63370⟩,⟨66673,67258⟩,⟨67472,67592⟩,⟨64773,64592⟩]) (.leaf [⟨62288,63240⟩,⟨66692,67373⟩,⟨67592,67712⟩,⟨64739,64592⟩])) (.cut (.leaf [⟨62544,63508⟩,⟨66283,67218⟩,⟨67472,67592⟩,⟨64810,64832⟩,⟨62984,63192⟩,⟨66613,65555⟩]) (.leaf [⟨62416,63379⟩,⟨66299,67168⟩,⟨67592,67712⟩,⟨64930,64832⟩]))) (by decide +kernel)

private theorem cover66 : rect ⟨67232,67712⟩ ⟨64352,64832⟩ :=
  cutX cover64 cover65

private theorem cover67 : rect ⟨67232,67712⟩ ⟨63872,64832⟩ :=
  cutY cover63 cover66

private theorem cover68 : rect ⟨66752,67712⟩ ⟨63872,64832⟩ :=
  cutX cover62 cover67

private theorem cover69 : rect ⟨66752,66992⟩ ⟨64832,65072⟩ :=
  tree_ok ⟨66752,66992⟩ ⟨64832,65072⟩ true (.cut (.cut (.leaf [⟨63616,64164⟩,⟨66188,66503⟩,⟨66752,66872⟩,⟨65064,64952⟩]) (.leaf [⟨63683,64230⟩,⟨65998,66399⟩,⟨66752,66872⟩,⟨65163,65072⟩])) (.cut (.leaf [⟨63490,64038⟩,⟨66199,66451⟩,⟨66922,66992⟩,⟨65280,64952⟩]) (.leaf [⟨63558,64104⟩,⟨66009,66345⟩,⟨66872,66992⟩,⟨65283,65072⟩]))) (by decide +kernel)

private theorem cover70 : rect ⟨66752,66992⟩ ⟨65072,65312⟩ :=
  tree_ok ⟨66752,66992⟩ ⟨65072,65312⟩ true (.cut (.cut (.leaf [⟨63751,64295⟩,⟨65811,66293⟩,⟨66752,66872⟩,⟨65264,65192⟩]) (.leaf [⟨63818,64361⟩,⟨65622,66191⟩,⟨66752,66872⟩,⟨65361,65312⟩])) (.cut (.leaf [⟨63627,64170⟩,⟨65820,66238⟩,⟨66872,66992⟩,⟨65384,65192⟩]) (.leaf [⟨63694,64237⟩,⟨65631,66136⟩,⟨66872,66992⟩,⟨65480,65312⟩]))) (by decide +kernel)

private theorem cover71 : rect ⟨66752,66992⟩ ⟨64832,65312⟩ :=
  cutY cover69 cover70

private theorem cover72 : rect ⟨66992,67232⟩ ⟨64832,65072⟩ :=
  tree_ok ⟨66992,67232⟩ ⟨64832,65072⟩ true (.cut (.cut (.leaf [⟨63364,63911⟩,⟨66212,66397⟩,⟨67148,67112⟩]) (.leaf [⟨63433,63978⟩,⟨66021,66290⟩,⟨66992,67112⟩,⟨65402,65072⟩])) (.cut (.leaf [⟨63238,63785⟩,⟨66226,66344⟩,⟨67376,67232⟩]) (.leaf [⟨63307,63852⟩,⟨66034,66237⟩,⟨67112,67232⟩,⟨65519,65072⟩]))) (by decide +kernel)

private theorem cover73 : rect ⟨66992,67232⟩ ⟨65072,65312⟩ :=
  tree_ok ⟨66992,67232⟩ ⟨65072,65312⟩ true (.cut (.cut (.leaf [⟨63502,64045⟩,⟨65831,66183⟩,⟨66992,67112⟩,⟨65503,65192⟩]) (.leaf [⟨63571,64112⟩,⟨65642,66079⟩,⟨66992,67112⟩,⟨65600,65312⟩])) (.cut (.leaf [⟨63377,63920⟩,⟨65842,66130⟩,⟨67112,67232⟩,⟨65619,65192⟩]) (.leaf [⟨63446,63988⟩,⟨65651,66026⟩,⟨67112,67232⟩,⟨65716,65312⟩]))) (by decide +kernel)

private theorem cover74 : rect ⟨66992,67232⟩ ⟨64832,65312⟩ :=
  cutY cover72 cover73

private theorem cover75 : rect ⟨66752,67232⟩ ⟨64832,65312⟩ :=
  cutX cover71 cover74

private theorem cover76 : rect ⟨66752,66992⟩ ⟨65312,65552⟩ :=
  tree_ok ⟨66752,66992⟩ ⟨65312,65552⟩ true (.cut (.cut (.leaf [⟨63886,64427⟩,⟨65435,66087⟩,⟨66752,66872⟩,⟨65460,65432⟩]) (.leaf [⟨63954,64493⟩,⟨65248,65985⟩,⟨66752,66872⟩,⟨65557,65552⟩])) (.cut (.leaf [⟨63762,64303⟩,⟨65444,66032⟩,⟨66872,66992⟩,⟨65579,65432⟩]) (.leaf [⟨63831,64370⟩,⟨65256,65929⟩,⟨66872,66992⟩,⟨65675,65552⟩]))) (by decide +kernel)

private theorem cover77 : rect ⟨66752,66992⟩ ⟨65552,65792⟩ :=
  tree_ok ⟨66752,66992⟩ ⟨65552,65792⟩ true (.cut (.cut (.leaf [⟨64022,64559⟩,⟨65063,65849⟩,⟨66752,66872⟩,⟨65685,65672⟩]) (.leaf [⟨64090,64626⟩,⟨64876,65660⟩,⟨66752,66872⟩,⟨65864,65792⟩])) (.cut (.leaf [⟨63900,64437⟩,⟨65069,65827⟩,⟨66872,66992⟩,⟨65771,65672⟩]) (.leaf [⟨63969,64504⟩,⟨64883,65666⟩,⟨66872,66992⟩,⟨65923,65792⟩]))) (by decide +kernel)

private theorem cover78 : rect ⟨66752,66992⟩ ⟨65312,65792⟩ :=
  cutY cover76 cover77

private theorem cover79 : rect ⟨66992,67232⟩ ⟨65312,65792⟩ :=
  tree_ok ⟨66992,67232⟩ ⟨65312,65792⟩ false (.cut (.cut (.cut (.leaf [⟨63639,64180⟩,⟨65452,65978⟩,⟨66992,67112⟩,⟨65695,65432⟩]) (.leaf [⟨63709,64247⟩,⟨65264,65873⟩,⟨66992,67112⟩,⟨65794,65552⟩])) (.cut (.leaf [⟨63516,64056⟩,⟨65461,65921⟩,⟨67112,67232⟩,⟨65814,65432⟩]) (.leaf [⟨63586,64124⟩,⟨65273,65816⟩,⟨67112,67232⟩,⟨65911,65552⟩]))) (.cut (.leaf [⟨63609,64554⟩,⟨64716,66039⟩,⟨66992,67112⟩,⟨65638,65792⟩,⟨63780,64431⟩,⟨64840,65775⟩,⟨66992,67112⟩,⟨65885,65792⟩]) (.leaf [⟨63487,64432⟩,⟨64724,66047⟩,⟨67112,67232⟩,⟨65697,65792⟩,⟨63776,64225⟩,⟨64932,65431⟩,⟨67112,67232⟩,⟨66268,65792⟩]))) (by decide +kernel)

private theorem cover80 : rect ⟨66752,67232⟩ ⟨65312,65792⟩ :=
  cutX cover78 cover79

private theorem cover81 : rect ⟨66752,67232⟩ ⟨64832,65792⟩ :=
  cutY cover75 cover80

private theorem cover82 : rect ⟨67232,67472⟩ ⟨64832,65312⟩ :=
  tree_ok ⟨67232,67472⟩ ⟨64832,65312⟩ false (.cut (.cut (.cut (.leaf [⟨63111,63658⟩,⟨66239,66292⟩,⟨67601,67352⟩]) (.leaf [⟨63181,63726⟩,⟨66046,66183⟩,⟨67323,67352⟩,⟨65813,65072⟩])) (.leaf [⟨62814,63773⟩,⟨65880,67039⟩,⟨67352,67472⟩,⟨64906,65072⟩,⟨62963,63666⟩,⟨65991,66476⟩,⟨67352,67472⟩,⟨65431,65072⟩])) (.cut (.cut (.leaf [⟨63252,63794⟩,⟨65854,66075⟩,⟨67232,67352⟩,⟨65736,65192⟩]) (.leaf [⟨63321,63863⟩,⟨65663,65972⟩,⟨67232,67352⟩,⟨65832,65312⟩])) (.leaf [⟨62956,63910⟩,⟨65498,66815⟩,⟨67352,67472⟩,⟨65116,65312⟩,⟨63044,63847⟩,⟨65563,66485⟩,⟨67352,67472⟩,⟨65423,65312⟩]))) (by decide +kernel)

private theorem cover83 : rect ⟨67472,67712⟩ ⟨64832,65312⟩ :=
  tree_ok ⟨67472,67712⟩ ⟨64832,65312⟩ false (.cut (.cut (.leaf [⟨62687,63645⟩,⟨65895,66988⟩,⟨67472,67592⟩,⟨65025,65072⟩,⟨63076,63368⟩,⟨66184,65530⟩]) (.leaf [⟨62561,63518⟩,⟨65910,66937⟩,⟨67592,67712⟩,⟨65144,65072⟩])) (.cut (.leaf [⟨62832,63784⟩,⟨65511,66761⟩,⟨67472,67592⟩,⟨65237,65312⟩,⟨63162,63548⟩,⟨65754,65529⟩]) (.leaf [⟨62706,63658⟩,⟨65524,66710⟩,⟨67592,67712⟩,⟨65354,65312⟩]))) (by decide +kernel)

private theorem cover84 : rect ⟨67232,67712⟩ ⟨64832,65312⟩ :=
  cutX cover82 cover83

private theorem cover85 : rect ⟨67232,67472⟩ ⟨65312,65792⟩ :=
  tree_ok ⟨67232,67472⟩ ⟨65312,65792⟩ false (.cut (.cut (.leaf [⟨63223,64173⟩,⟨65106,66449⟩,⟨67232,67352⟩,⟨65388,65552⟩,⟨63375,64064⟩,⟨65217,66085⟩,⟨67232,67352⟩,⟨65727,65552⟩]) (.leaf [⟨63099,64048⟩,⟨65117,66460⟩,⟨67352,67472⟩,⟨65446,65552⟩,⟨63367,63856⟩,⟨65313,65602⟩,⟨67352,67472⟩,⟨66238,65552⟩])) (.cut (.leaf [⟨63365,64309⟩,⟨64731,66057⟩,⟨67232,67352⟩,⟨65753,65792⟩,⟨63765,64023⟩,⟨65020,64971⟩]) (.leaf [⟨63243,64186⟩,⟨64740,66067⟩,⟨67352,67472⟩,⟨65810,65792⟩]))) (by decide +kernel)

private theorem cover86 : rect ⟨67472,67712⟩ ⟨65312,65792⟩ :=
  tree_ok ⟨67472,67712⟩ ⟨65312,65792⟩ false (.cut (.cut (.leaf [⟨62976,63923⟩,⟨65129,66473⟩,⟨67472,67592⟩,⟨65503,65552⟩,⟨63358,63652⟩,⟨65406,65129⟩]) (.leaf [⟨62852,63799⟩,⟨65140,66484⟩,⟨67592,67712⟩,⟨65562,65552⟩])) (.cut (.leaf [⟨63121,64062⟩,⟨64750,66076⟩,⟨67472,67592⟩,⟨65869,65792⟩]) (.leaf [⟨62999,63939⟩,⟨64760,66087⟩,⟨67592,67712⟩,⟨65926,65792⟩]))) (by decide +kernel)

private theorem cover87 : rect ⟨67232,67712⟩ ⟨65312,65792⟩ :=
  cutX cover85 cover86

private theorem cover88 : rect ⟨67232,67712⟩ ⟨64832,65792⟩ :=
  cutY cover84 cover87

private theorem cover89 : rect ⟨66752,67712⟩ ⟨64832,65792⟩ :=
  cutX cover81 cover88

private theorem cover90 : rect ⟨66752,67712⟩ ⟨63872,65792⟩ :=
  cutY cover68 cover89

private theorem cover91 : rect ⟨65792,67712⟩ ⟨63872,65792⟩ :=
  cutX cover57 cover90

private theorem cover92 : rect ⟨65792,67712⟩ ⟨61952,65792⟩ :=
  cutY cover8 cover91

private theorem cover93 : rect ⟨67712,68672⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨67712,68672⟩ ⟨61952,63872⟩ false (.cut (.leaf [⟨62175,63264⟩,⟨67490,68672⟩,⟨67712,68672⟩,⟨62560,62912⟩,⟨62175,62309⟩,⟨68524,67623⟩]) (.cut (.leaf [⟨62106,63787⟩,⟨66395,68192⟩,⟨67712,68192⟩,⟨63592,63872⟩,⟨62106,62750⟩,⟨67492,67523⟩,⟨68992,68192⟩]) (.cut (.leaf [⟨61704,62216⟩,⟨68108,67897⟩]) (.cut (.leaf [⟨61671,62501⟩,⟨67523,68017⟩,⟨68525,68432⟩]) (.leaf [⟨61241,62225⟩,⟨67585,68226⟩,⟨68567,68672⟩,⟨64597,63872⟩]))))) (by decide +kernel)

private theorem cover94 : rect ⟨68672,69632⟩ ⟨61952,62912⟩ :=
  tree_ok ⟨68672,69632⟩ ⟨61952,62912⟩ true (.leaf [⟨60473,62081⟩,⟨67828,69632⟩,⟨68672,69632⟩,⟨62390,62912⟩,⟨60473,61414⟩,⟨68564,69145⟩,⟨69742,69632⟩]) (by decide +kernel)

private theorem cover95 : rect ⟨68672,69632⟩ ⟨62912,63872⟩ :=
  tree_ok ⟨68672,69632⟩ ⟨62912,63872⟩ true (.cut (.cut (.leaf [⟨60851,61649⟩,⟨68256,68290⟩,⟨70241,69152⟩]) (.cut (.leaf [⟨60815,61947⟩,⟨67652,68434⟩,⟨68672,68912⟩,⟨64312,63872⟩]) (.leaf [⟨60393,61669⟩,⟨67721,68643⟩,⟨68912,69152⟩,⟨64287,63872⟩]))) (.cut (.leaf [⟨60015,61079⟩,⟨68419,68677⟩,⟨70434,69632⟩]) (.cut (.leaf [⟨59976,61389⟩,⟨67795,68847⟩,⟨69152,69392⟩,⟨64272,63872⟩]) (.leaf [⟨59564,61109⟩,⟨67871,69050⟩,⟨69392,69632⟩,⟨64261,63872⟩])))) (by decide +kernel)

private theorem cover96 : rect ⟨68672,69632⟩ ⟨61952,63872⟩ :=
  cutY cover94 cover95

private theorem cover97 : rect ⟨67712,69632⟩ ⟨61952,63872⟩ :=
  cutX cover93 cover96

private theorem cover98 : rect ⟨67712,68192⟩ ⟨63872,64352⟩ :=
  tree_ok ⟨67712,68192⟩ ⟨63872,64352⟩ true (.cut (.leaf [⟨62079,63324⟩,⟨66616,67952⟩,⟨67712,67952⟩,⟨64119,64352⟩,⟨62079,62959⟩,⟨67002,67414⟩,⟨68022,67952⟩]) (.cut (.leaf [⟨61873,62561⟩,⟨67442,67219⟩]) (.leaf [⟨61642,62704⟩,⟨67037,67667⟩,⟨67952,68192⟩,⟨64536,64352⟩]))) (by decide +kernel)

private theorem cover99 : rect ⟨67712,68192⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨67712,68192⟩ ⟨64352,64832⟩ true (.cut (.cut (.leaf [⟨62012,63109⟩,⟨66594,67586⟩,⟨67712,67952⟩,⟨64458,64592⟩,⟨62227,62955⟩,⟨66757,66752⟩]) (.leaf [⟨62159,63249⟩,⟨66201,67344⟩,⟨67712,67952⟩,⟨64682,64832⟩,⟨62341,63119⟩,⟨66338,66644⟩,⟨67752,67952⟩,⟨65401,64832⟩])) (.cut (.leaf [⟨61752,62847⟩,⟨66637,67493⟩,⟨67952,68192⟩,⟨64695,64592⟩]) (.leaf [⟨61902,62990⟩,⟨66239,67249⟩,⟨67952,68192⟩,⟨64918,64832⟩]))) (by decide +kernel)

private theorem cover100 : rect ⟨67712,68192⟩ ⟨63872,64832⟩ :=
  cutY cover98 cover99

private theorem cover101 : rect ⟨68192,68672⟩ ⟨63872,64352⟩ :=
  tree_ok ⟨68192,68672⟩ ⟨63872,64352⟩ true (.cut (.cut (.leaf [⟨61440,62292⟩,⟨67496,67430⟩]) (.leaf [⟨61337,62438⟩,⟨67087,67654⟩,⟨68280,68432⟩,⟨64869,64352⟩])) (.cut (.leaf [⟨61012,62022⟩,⟨67553,67642⟩,⟨69561,68672⟩]) (.leaf [⟨61072,62171⟩,⟨67140,67565⟩,⟨68750,68672⟩]))) (by decide +kernel)

private theorem cover102 : rect ⟨68192,68672⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨68192,68672⟩ ⟨64352,64832⟩ true (.cut (.cut (.leaf [⟨61491,62584⟩,⟨66682,67401⟩,⟨68192,68432⟩,⟨64929,64592⟩]) (.leaf [⟨61644,62730⟩,⟨66280,67153⟩,⟨68192,68432⟩,⟨65153,64832⟩])) (.cut (.leaf [⟨61228,62319⟩,⟨66731,67308⟩,⟨68432,68672⟩,⟨65163,64592⟩]) (.leaf [⟨61384,62468⟩,⟨66326,67058⟩,⟨68432,68672⟩,⟨65386,64832⟩]))) (by decide +kernel)

private theorem cover103 : rect ⟨68192,68672⟩ ⟨63872,64832⟩ :=
  cutY cover101 cover102

private theorem cover104 : rect ⟨67712,68672⟩ ⟨63872,64832⟩ :=
  cutX cover100 cover103

private theorem cover105 : rect ⟨67712,68192⟩ ⟨64832,65312⟩ :=
  tree_ok ⟨67712,68192⟩ ⟨64832,65312⟩ true (.cut (.cut (.leaf [⟨62307,63390⟩,⟨65810,67107⟩,⟨67712,67952⟩,⟨64900,65072⟩,⟨62444,63292⟩,⟨65913,66583⟩,⟨67712,67952⟩,⟨65380,65072⟩]) (.leaf [⟨62455,63531⟩,⟨65423,66874⟩,⟨67712,67952⟩,⟨65114,65312⟩,⟨62539,63471⟩,⟨65485,66554⟩,⟨67712,67952⟩,⟨65406,65312⟩])) (.cut (.leaf [⟨62053,63133⟩,⟨65845,67006⟩,⟨67952,68192⟩,⟨65139,65072⟩]) (.leaf [⟨62204,63277⟩,⟨65455,66769⟩,⟨67952,68192⟩,⟨65353,65312⟩]))) (by decide +kernel)

private theorem cover106 : rect ⟨67712,68192⟩ ⟨65312,65792⟩ :=
  tree_ok ⟨67712,68192⟩ ⟨65312,65792⟩ true (.cut (.cut (.cut (.leaf [⟨62728,63673⟩,⟨65153,66432⟩,⟨67712,67832⟩,⟨65679,65552⟩]) (.leaf [⟨62604,63548⟩,⟨65166,66379⟩,⟨67832,67952⟩,⟨65797,65552⟩])) (.leaf [⟨62753,63815⟩,⟨64656,66228⟩,⟨67712,67952⟩,⟨65702,65792⟩,⟨63051,63605⟩,⟨64870,65309⟩,⟨67712,67952⟩,⟨66530,65792⟩])) (.cut (.leaf [⟨62355,63422⟩,⟨65066,66539⟩,⟨67952,68192⟩,⟨65561,65552⟩]) (.leaf [⟨62507,63567⟩,⟨64680,66254⟩,⟨67952,68192⟩,⟨65818,65792⟩]))) (by decide +kernel)

private theorem cover107 : rect ⟨67712,68192⟩ ⟨64832,65792⟩ :=
  cutY cover105 cover106

private theorem cover108 : rect ⟨68192,68672⟩ ⟨64832,65312⟩ :=
  tree_ok ⟨68192,68672⟩ ⟨64832,65312⟩ true (.cut (.cut (.leaf [⟨61797,62876⟩,⟨65883,66909⟩,⟨68192,68432⟩,⟨65372,65072⟩]) (.leaf [⟨61951,63023⟩,⟨65488,66669⟩,⟨68192,68432⟩,⟨65587,65312⟩])) (.cut (.leaf [⟨61540,62618⟩,⟨65923,66813⟩,⟨68432,68672⟩,⟨65603,65072⟩]) (.leaf [⟨61697,62767⟩,⟨65525,66568⟩,⟨68432,68672⟩,⟨65820,65312⟩]))) (by decide +kernel)

private theorem cover109 : rect ⟨68192,68672⟩ ⟨65312,65792⟩ :=
  tree_ok ⟨68192,68672⟩ ⟨65312,65792⟩ true (.cut (.cut (.leaf [⟨62105,63171⟩,⟨65094,66436⟩,⟨68192,68432⟩,⟨65795,65552⟩]) (.leaf [⟨62260,63318⟩,⟨64707,66201⟩,⟨68192,68432⟩,⟨66004,65792⟩])) (.cut (.leaf [⟨61854,62918⟩,⟨65128,66331⟩,⟨68432,68672⟩,⟨66029,65552⟩]) (.leaf [⟨62011,63068⟩,⟨64736,66095⟩,⟨68432,68672⟩,⟨66236,65792⟩]))) (by decide +kernel)

private theorem cover110 : rect ⟨68192,68672⟩ ⟨64832,65792⟩ :=
  cutY cover108 cover109

private theorem cover111 : rect ⟨67712,68672⟩ ⟨64832,65792⟩ :=
  cutX cover107 cover110

private theorem cover112 : rect ⟨67712,68672⟩ ⟨63872,65792⟩ :=
  cutY cover104 cover111

private theorem cover113 : rect ⟨68672,69152⟩ ⟨63872,64352⟩ :=
  tree_ok ⟨68672,69152⟩ ⟨63872,64352⟩ true (.cut (.cut (.leaf [⟨60648,61750⟩,⟨67614,67736⟩,⟨69767,68912⟩]) (.leaf [⟨60806,61902⟩,⟨67197,67476⟩,⟨69230,68912⟩])) (.cut (.leaf [⟨60378,61478⟩,⟨67677,67653⟩]) (.leaf [⟨60539,61633⟩,⟨67255,67389⟩,⟨69711,69152⟩]))) (by decide +kernel)

private theorem cover114 : rect ⟨68672,69152⟩ ⟨64352,64832⟩ :=
  tree_ok ⟨68672,69152⟩ ⟨64352,64832⟩ true (.cut (.cut (.leaf [⟨60966,62054⟩,⟨66783,67216⟩,⟨68694,68912⟩,⟨65438,64592⟩]) (.leaf [⟨61124,62206⟩,⟨66373,66963⟩,⟨68672,68912⟩,⟨65619,64832⟩])) (.cut (.leaf [⟨60702,61788⟩,⟨66838,67126⟩,⟨69175,69152⟩]) (.leaf [⟨60863,61943⟩,⟨66423,66870⟩,⟨68912,69152⟩,⟨65847,64832⟩]))) (by decide +kernel)

private theorem cover115 : rect ⟨68672,69152⟩ ⟨63872,64832⟩ :=
  cutY cover113 cover114

private theorem cover116 : rect ⟨69152,69632⟩ ⟨63872,64832⟩ :=
  tree_ok ⟨69152,69632⟩ ⟨63872,64832⟩ false (.cut (.cut (.cut (.leaf [⟨60107,61205⟩,⟨67745,67571⟩]) (.leaf [⟨60271,61363⟩,⟨67318,67303⟩])) (.leaf [⟨59515,61426⟩,⟨67017,69247⟩,⟨69392,69632⟩,⟨64088,64352⟩,⟨59953,61126⟩,⟨67346,67420⟩,⟨70275,69632⟩])) (.cut (.cut (.leaf [⟨60437,61521⟩,⟨66896,67036⟩,⟨69665,69392⟩]) (.leaf [⟨60601,61679⟩,⟨66477,66777⟩,⟨69152,69392⟩,⟨66076,64832⟩])) (.leaf [⟨59854,61744⟩,⟨66179,68665⟩,⟨69392,69632⟩,⟨64599,64832⟩,⟨60352,61405⟩,⟨66544,66629⟩,⟨69730,69632⟩]))) (by decide +kernel)

private theorem cover117 : rect ⟨68672,69632⟩ ⟨63872,64832⟩ :=
  cutX cover115 cover116

private theorem cover118 : rect ⟨68672,69152⟩ ⟨64832,65792⟩ :=
  tree_ok ⟨68672,69152⟩ ⟨64832,65792⟩ false (.cut (.cut (.cut (.leaf [⟨61283,62358⟩,⟨65967,66713⟩,⟨68672,68912⟩,⟨65838,65072⟩]) (.leaf [⟨61443,62510⟩,⟨65565,66465⟩,⟨68672,68912⟩,⟨66055,65312⟩])) (.cut (.leaf [⟨61025,62098⟩,⟨66013,66616⟩,⟨68912,69152⟩,⟨66068,65072⟩]) (.leaf [⟨61187,62254⟩,⟨65606,66369⟩,⟨68912,69152⟩,⟨66281,65312⟩]))) (.cut (.leaf [⟨61285,63146⟩,⟨64431,67113⟩,⟨68672,68912⟩,⟨65487,65792⟩,⟨61633,62905⟩,⟨64678,66483⟩,⟨68672,68912⟩,⟨66039,65792⟩]) (.leaf [⟨61035,62892⟩,⟨64467,67152⟩,⟨68912,69152⟩,⟨65602,65792⟩,⟨61612,62498⟩,⟨64873,65503⟩,⟨68912,69152⟩,⟨67022,65792⟩]))) (by decide +kernel)

private theorem cover119 : rect ⟨69152,69632⟩ ⟨64832,65792⟩ :=
  tree_ok ⟨69152,69632⟩ ⟨64832,65792⟩ false (.cut (.cut (.leaf [⟨60451,62323⟩,⟨65307,68067⟩,⟨69152,69392⟩,⟨64958,65312⟩,⟨60703,62150⟩,⟨65489,67169⟩,⟨69152,69392⟩,⟨65739,65312⟩]) (.leaf [⟨60194,62061⟩,⟨65357,68095⟩,⟨69392,69632⟩,⟨65095,65312⟩,⟨60720,61706⟩,⟨65732,65990⟩,⟨69392,69632⟩,⟨66890,65312⟩])) (.cut (.leaf [⟨60785,62637⟩,⟨64506,67194⟩,⟨69152,69392⟩,⟨65717,65792⟩,⟨61590,62093⟩,⟨65071,64529⟩]) (.leaf [⟨60533,62381⟩,⟨64547,67241⟩,⟨69392,69632⟩,⟨65830,65792⟩]))) (by decide +kernel)

private theorem cover120 : rect ⟨68672,69632⟩ ⟨64832,65792⟩ :=
  cutX cover118 cover119

private theorem cover121 : rect ⟨68672,69632⟩ ⟨63872,65792⟩ :=
  cutY cover117 cover120

private theorem cover122 : rect ⟨67712,69632⟩ ⟨63872,65792⟩ :=
  cutX cover112 cover121

private theorem cover123 : rect ⟨67712,69632⟩ ⟨61952,65792⟩ :=
  cutY cover97 cover122

private theorem cover124 : rect ⟨65792,69632⟩ ⟨61952,65792⟩ :=
  cutX cover92 cover123

private theorem cover125 : rect ⟨65792,66032⟩ ⟨65792,66272⟩ :=
  tree_ok ⟨65792,66032⟩ ⟨65792,66272⟩ false (.cut (.cut (.leaf [⟨65114,65651⟩,⟨64676,65450⟩]) (.cut (.leaf [⟨64996,65532⟩,⟨64676,65450⟩]) (.cut (.leaf [⟨65206,65475⟩,⟨64731,65119⟩]) (.leaf [⟨65060,65535⟩,⟨64555,65206⟩])))) (.leaf [⟨65298,65537⟩,⟨64559,65027⟩])) (by decide +kernel)

private theorem cover126 : rect ⟨66032,66272⟩ ⟨65792,66032⟩ :=
  tree_ok ⟨66032,66272⟩ ⟨65792,66032⟩ true (.cut (.cut (.leaf [⟨64877,65413⟩,⟨64675,65451⟩]) (.cut (.leaf [⟨65001,65476⟩,⟨64554,65207⟩]) (.leaf [⟨64941,65417⟩,⟨64553,65207⟩]))) (.cut (.leaf [⟨64757,65293⟩,⟨64677,65453⟩]) (.leaf [⟨64823,65357⟩,⟨64496,65268⟩,⟨66152,66272⟩,⟨65927,66032⟩,⟨64852,65335⟩,⟨64518,65223⟩]))) (by decide +kernel)

private theorem cover127 : rect ⟨66032,66272⟩ ⟨66032,66272⟩ :=
  tree_ok ⟨66032,66272⟩ ⟨66032,66272⟩ true (.cut (.cut (.cut (.leaf [⟨65152,65420⟩,⟨64551,64937⟩]) (.leaf [⟨65006,65480⟩,⟨64374,65025⟩,⟨66092,66152⟩,⟨66222,66152⟩])) (.leaf [⟨65244,65365⟩,⟨64583,64728⟩])) (.cut (.leaf [⟨64888,65421⟩,⟨64317,65083⟩,⟨66152,66272⟩,⟨66105,66152⟩,⟨65032,65315⟩,⟨64421,64867⟩,⟨66152,66272⟩,⟨66313,66152⟩]) (.leaf [⟨64953,65485⟩,⟨64137,64900⟩,⟨66152,66272⟩,⟨66281,66272⟩]))) (by decide +kernel)

private theorem cover128 : rect ⟨66032,66272⟩ ⟨65792,66272⟩ :=
  cutY cover126 cover127

private theorem cover129 : rect ⟨65792,66272⟩ ⟨65792,66272⟩ :=
  cutX cover125 cover128

private theorem cover130 : rect ⟨65792,66272⟩ ⟨66272,66752⟩ :=
  tree_ok ⟨65792,66272⟩ ⟨66272,66752⟩ true (.cut (.leaf []) (.leaf [⟨65191,65429⟩,⟨64260,64663⟩,⟨66032,66101⟩,⟨66528,66272⟩])) (by decide +kernel)

private theorem cover131 : rect ⟨65792,66272⟩ ⟨65792,66752⟩ :=
  cutY cover129 cover130

private theorem cover132 : rect ⟨66272,66512⟩ ⟨65792,66032⟩ :=
  tree_ok ⟨66272,66512⟩ ⟨65792,66032⟩ true (.cut (.cut (.leaf [⟨64638,65173⟩,⟨64679,65455⟩]) (.leaf [⟨64704,65238⟩,⟨64497,65269⟩,⟨66272,66392⟩,⟨65987,66032⟩,⟨64853,65128⟩,⟨64606,65044⟩])) (.cut (.leaf [⟨64518,65053⟩,⟨64681,65458⟩]) (.leaf [⟨64585,65118⟩,⟨64499,65271⟩,⟨66392,66512⟩,⟨66046,66032⟩]))) (by decide +kernel)

private theorem cover133 : rect ⟨66272,66512⟩ ⟨66032,66272⟩ :=
  tree_ok ⟨66272,66512⟩ ⟨66032,66272⟩ true (.cut (.cut (.leaf [⟨64770,65302⟩,⟨64318,65084⟩,⟨66272,66392⟩,⟨66164,66152⟩]) (.leaf [⟨64836,65367⟩,⟨64136,64900⟩,⟨66272,66392⟩,⟨66340,66272⟩])) (.cut (.leaf [⟨64652,65183⟩,⟨64319,65085⟩,⟨66392,66512⟩,⟨66223,66152⟩]) (.leaf [⟨64718,65249⟩,⟨64137,64900⟩,⟨66392,66512⟩,⟨66399,66272⟩]))) (by decide +kernel)

private theorem cover134 : rect ⟨66272,66512⟩ ⟨65792,66272⟩ :=
  cutY cover132 cover133

private theorem cover135 : rect ⟨66512,66752⟩ ⟨65792,66272⟩ :=
  tree_ok ⟨66512,66752⟩ ⟨65792,66272⟩ false (.cut (.cut (.cut (.leaf [⟨64398,64933⟩,⟨64684,65462⟩,⟨66512,66632⟩,⟨65926,65912⟩]) (.leaf [⟨64466,64999⟩,⟨64501,65274⟩,⟨66512,66632⟩,⟨66104,66032⟩])) (.cut (.leaf [⟨64279,64812⟩,⟨64689,65464⟩,⟨66632,66752⟩,⟨65986,65912⟩]) (.leaf [⟨64347,64879⟩,⟨64504,65276⟩,⟨66632,66752⟩,⟨66164,66032⟩]))) (.cut (.leaf [⟨64363,65304⟩,⟨63967,65259⟩,⟨66512,66632⟩,⟨66119,66272⟩,⟨64535,65178⟩,⟨64091,64999⟩,⟨66512,66632⟩,⟨66365,66272⟩]) (.leaf [⟨64245,65184⟩,⟨63969,65261⟩,⟨66632,66752⟩,⟨66178,66272⟩,⟨64534,64975⟩,⟨64175,64825⟩,⟨66632,66752⟩,⟨66588,66272⟩]))) (by decide +kernel)

private theorem cover136 : rect ⟨66272,66752⟩ ⟨65792,66272⟩ :=
  cutX cover134 cover135

private theorem cover137 : rect ⟨66272,66512⟩ ⟨66272,66752⟩ :=
  tree_ok ⟨66272,66512⟩ ⟨66272,66752⟩ false (.cut (.cut (.leaf [⟨64902,65432⟩,⟨63957,64716⟩,⟨66272,66392⟩,⟨66515,66392⟩]) (.leaf [⟨64617,65552⟩,⟨63610,64884⟩,⟨66392,66512⟩,⟨66414,66512⟩,⟨64896,65349⟩,⟨63807,64467⟩,⟨66392,66512⟩,⟨66808,66512⟩])) (.leaf [⟨65089,65325⟩,⟨63964,64297⟩,⟨66272,65933⟩])) (by decide +kernel)

private theorem cover138 : rect ⟨66512,66752⟩ ⟨66272,66752⟩ :=
  tree_ok ⟨66512,66752⟩ ⟨66272,66752⟩ false (.cut (.cut (.leaf [⟨64500,65434⟩,⟨63610,64884⟩,⟨66512,66632⟩,⟨66473,66512⟩,⟨64896,65148⟩,⟨63889,64294⟩,⟨66512,66254⟩]) (.leaf [⟨64383,65316⟩,⟨63611,64885⟩,⟨66632,66752⟩,⟨66531,66512⟩])) (.cut (.leaf [⟨64804,65329⟩,⟨63598,64347⟩,⟨66512,66632⟩,⟨66977,66632⟩]) (.leaf [⟨64522,65449⟩,⟨63253,64512⟩,⟨66632,66752⟩,⟨66880,66752⟩]))) (by decide +kernel)

private theorem cover139 : rect ⟨66272,66752⟩ ⟨66272,66752⟩ :=
  cutX cover137 cover138

private theorem cover140 : rect ⟨66272,66752⟩ ⟨65792,66752⟩ :=
  cutY cover136 cover139

private theorem cover141 : rect ⟨65792,66752⟩ ⟨65792,66752⟩ :=
  cutX cover131 cover140

private theorem cover142 : rect ⟨65792,66752⟩ ⟨66752,67712⟩ :=
  tree_ok ⟨65792,66752⟩ ⟨66752,67712⟩ true (.cut (.leaf []) (.cut (.cut (.leaf []) (.leaf [⟨64993,65227⟩,⟨63666,63930⟩,⟨66512,65762⟩])) (.leaf []))) (by decide +kernel)

private theorem cover143 : rect ⟨65792,66752⟩ ⟨65792,67712⟩ :=
  cutY cover141 cover142

private theorem cover144 : rect ⟨66752,66992⟩ ⟨65792,66272⟩ :=
  tree_ok ⟨66752,66992⟩ ⟨65792,66272⟩ false (.cut (.cut (.leaf [⟨63989,64931⟩,⟨64337,65644⟩,⟨66752,66872⟩,⟨65879,66032⟩,⟨64161,64807⟩,⟨64459,65381⟩,⟨66752,66872⟩,⟨66126,66032⟩]) (.leaf [⟨63869,64810⟩,⟨64342,65648⟩,⟨66872,66992⟩,⟨65939,66032⟩,⟨64160,64601⟩,⟨64550,65205⟩,⟨66872,66992⟩,⟨66354,66032⟩])) (.cut (.leaf [⟨64127,65065⟩,⟨63972,65264⟩,⟨66752,66872⟩,⟨66236,66272⟩,⟨64530,64774⟩,⟨64259,64656⟩,⟨66752,66782⟩,⟨66937,66272⟩]) (.leaf [⟨64008,64945⟩,⟨63975,65268⟩,⟨66872,66992⟩,⟨66295,66272⟩]))) (by decide +kernel)

private theorem cover145 : rect ⟨66992,67232⟩ ⟨65792,66272⟩ :=
  tree_ok ⟨66992,67232⟩ ⟨65792,66272⟩ false (.cut (.cut (.leaf [⟨63749,64689⟩,⟨64346,65654⟩,⟨66992,67112⟩,⟨65998,66032⟩,⟨64158,64396⟩,⟨64639,64855⟩,⟨66992,66955⟩]) (.leaf [⟨63629,64568⟩,⟨64352,65660⟩,⟨67112,67232⟩,⟨66056,66032⟩])) (.cut (.leaf [⟨63890,64825⟩,⟨63978,65271⟩,⟨66992,67112⟩,⟨66354,66272⟩]) (.leaf [⟨63771,64706⟩,⟨63982,65276⟩,⟨67112,67232⟩,⟨66412,66272⟩]))) (by decide +kernel)

private theorem cover146 : rect ⟨66752,67232⟩ ⟨65792,66272⟩ :=
  cutX cover144 cover145

private theorem cover147 : rect ⟨66752,67232⟩ ⟨66272,66752⟩ :=
  tree_ok ⟨66752,67232⟩ ⟨66272,66752⟩ true (.cut (.cut (.cut (.leaf [⟨64266,65198⟩,⟨63612,64887⟩,⟨66752,66872⟩,⟨66589,66512⟩]) (.leaf [⟨64149,65080⟩,⟨63612,64888⟩,⟨66872,66992⟩,⟨66648,66512⟩])) (.leaf [⟨64290,65332⟩,⟨63138,64628⟩,⟨66752,66992⟩,⟨66654,66752⟩,⟨64569,65133⟩,⟨63332,64212⟩,⟨66752,66992⟩,⟨67037,66752⟩])) (.cut (.leaf [⟨63914,64961⟩,⟨63501,65011⟩,⟨66992,67232⟩,⟨66422,66512⟩,⟨64209,64751⟩,⟨63707,64565⟩,⟨66992,67232⟩,⟨66830,66512⟩]) (.leaf [⟨64057,65098⟩,⟨63140,64631⟩,⟨66992,67232⟩,⟨66770,66752⟩]))) (by decide +kernel)

private theorem cover148 : rect ⟨66752,67232⟩ ⟨65792,66752⟩ :=
  cutY cover146 cover147

private theorem cover149 : rect ⟨67232,67712⟩ ⟨65792,66272⟩ :=
  tree_ok ⟨67232,67712⟩ ⟨65792,66272⟩ true (.cut (.cut (.cut (.leaf [⟨63508,64446⟩,⟨64359,65668⟩,⟨67232,67352⟩,⟨66113,66032⟩]) (.leaf [⟨63388,64324⟩,⟨64367,65675⟩,⟨67352,67472⟩,⟨66171,66032⟩])) (.leaf [⟨63532,64585⟩,⟨63874,65405⟩,⟨67232,67472⟩,⟨66185,66272⟩,⟨63834,64371⟩,⟨64087,64944⟩,⟨67232,67472⟩,⟨66605,66272⟩])) (.cut (.leaf [⟨63146,64202⟩,⟨64261,65810⟩,⟨67472,67712⟩,⟨65946,66032⟩,⟨63451,63986⟩,⟨64477,65183⟩,⟨67472,67712⟩,⟨66515,66032⟩]) (.leaf [⟨63293,64344⟩,⟨63886,65418⟩,⟨67472,67712⟩,⟨66302,66272⟩]))) (by decide +kernel)

private theorem cover150 : rect ⟨67232,67712⟩ ⟨66272,66752⟩ :=
  tree_ok ⟨67232,67712⟩ ⟨66272,66752⟩ true (.cut (.cut (.leaf [⟨63678,64724⟩,⟨63507,65018⟩,⟨67232,67472⟩,⟨66538,66512⟩]) (.leaf [⟨63824,64863⟩,⟨63143,64635⟩,⟨67232,67472⟩,⟨66885,66752⟩])) (.cut (.leaf [⟨63441,64485⟩,⟨63516,65028⟩,⟨67472,67712⟩,⟨66654,66512⟩]) (.leaf [⟨63589,64627⟩,⟨63149,64643⟩,⟨67472,67712⟩,⟨66999,66752⟩]))) (by decide +kernel)

private theorem cover151 : rect ⟨67232,67712⟩ ⟨65792,66752⟩ :=
  cutY cover149 cover150

private theorem cover152 : rect ⟨66752,67712⟩ ⟨65792,66752⟩ :=
  cutX cover148 cover151

private theorem cover153 : rect ⟨66752,67232⟩ ⟨66752,67712⟩ :=
  tree_ok ⟨66752,67232⟩ ⟨66752,67712⟩ false (.cut (.cut (.leaf [⟨64431,65468⟩,⟨62782,64255⟩,⟨66752,66992⟩,⟨66997,66992⟩]) (.cut (.leaf [⟨64202,65236⟩,⟨62780,64253⟩,⟨66992,67232⟩,⟨67114,66992⟩]) (.leaf [⟨64347,65374⟩,⟨62425,63879⟩,⟨66992,67232⟩,⟨67453,67232⟩]))) (.leaf [⟨64815,65272⟩,⟨62747,63418⟩,⟨66752,66425⟩])) (by decide +kernel)

private theorem cover154 : rect ⟨67232,67712⟩ ⟨66752,67712⟩ :=
  tree_ok ⟨67232,67712⟩ ⟨66752,67712⟩ false (.cut (.cut (.leaf [⟨63651,65477⟩,⟨62104,64578⟩,⟨67232,67472⟩,⟨66937,67232⟩,⟨64011,65220⟩,⟨62349,64038⟩,⟨67232,67472⟩,⟨67422,67232⟩]) (.leaf [⟨63422,65243⟩,⟨62106,64581⟩,⟨67472,67712⟩,⟨67055,67232⟩,⟨64012,64827⟩,⟨62504,63697⟩,⟨67472,67712⟩,⟨67839,67232⟩])) (.cut (.leaf [⟨64265,65287⟩,⟨62064,63504⟩,⟨67232,67472⟩,⟨67898,67472⟩]) (.leaf [⟨63725,65528⟩,⟨61398,63814⟩,⟨67472,67712⟩,⟨67736,67712⟩]))) (by decide +kernel)

private theorem cover155 : rect ⟨66752,67712⟩ ⟨66752,67712⟩ :=
  cutX cover153 cover154

private theorem cover156 : rect ⟨66752,67712⟩ ⟨65792,67712⟩ :=
  cutY cover152 cover155

private theorem cover157 : rect ⟨65792,67712⟩ ⟨65792,67712⟩ :=
  cutX cover143 cover156

private theorem cover158 : rect ⟨65792,67712⟩ ⟨67712,69632⟩ :=
  tree_ok ⟨65792,67712⟩ ⟨67712,69632⟩ true (.cut (.leaf []) (.cut (.cut (.leaf []) (.leaf [⟨64655,65107⟩,⟨62156,62674⟩,⟨67232,66051⟩])) (.leaf []))) (by decide +kernel)

private theorem cover159 : rect ⟨65792,67712⟩ ⟨65792,69632⟩ :=
  cutY cover157 cover158

private theorem cover160 : rect ⟨67712,68192⟩ ⟨65792,66752⟩ :=
  tree_ok ⟨67712,68192⟩ ⟨65792,66752⟩ false (.cut (.cut (.cut (.leaf [⟨62903,63957⟩,⟨64278,65830⟩,⟨67712,67952⟩,⟨66062,66032⟩]) (.leaf [⟨63052,64102⟩,⟨63901,65435⟩,⟨67712,67952⟩,⟨66417,66272⟩])) (.cut (.leaf [⟨62659,63712⟩,⟨64298,65853⟩,⟨67952,68192⟩,⟨66176,66032⟩]) (.leaf [⟨62812,63859⟩,⟨63917,65453⟩,⟨67952,68192⟩,⟨66532,66272⟩]))) (.cut (.leaf [⟨62884,64722⟩,⟨62834,65372⟩,⟨67712,67952⟩,⟨66473,66752⟩,⟨63278,64444⟩,⟨63105,64769⟩,⟨67712,67952⟩,⟨67011,66752⟩]) (.leaf [⟨62648,64481⟩,⟨62847,65387⟩,⟨67952,68192⟩,⟨66590,66752⟩,⟨63271,64047⟩,⟨63272,64434⟩,⟨67952,68192⟩,⟨67428,66752⟩]))) (by decide +kernel)

private theorem cover161 : rect ⟨68192,68672⟩ ⟨65792,66752⟩ :=
  tree_ok ⟨68192,68672⟩ ⟨65792,66752⟩ false (.cut (.cut (.leaf [⟨62097,63945⟩,⟨63608,66214⟩,⟨68192,68432⟩,⟨65992,66272⟩,⟨62491,63670⟩,⟨63882,65598⟩,⟨68192,68432⟩,⟨66536,66272⟩]) (.leaf [⟨61853,63698⟩,⟨63631,66243⟩,⟨68432,68672⟩,⟨66106,66272⟩,⟨62473,63271⟩,⟨64061,65096⟩,⟨68432,68672⟩,⟨67105,66272⟩])) (.cut (.leaf [⟨62412,64241⟩,⟨62860,65404⟩,⟨68192,68432⟩,⟨66706,66752⟩,⟨63263,63654⟩,⟨63439,63940⟩,⟨68192,68022⟩]) (.leaf [⟨62174,63999⟩,⟨62877,65423⟩,⟨68432,68672⟩,⟨66822,66752⟩]))) (by decide +kernel)

private theorem cover162 : rect ⟨67712,68672⟩ ⟨65792,66752⟩ :=
  cutX cover160 cover161

private theorem cover163 : rect ⟨67712,68192⟩ ⟨66752,67712⟩ :=
  tree_ok ⟨67712,68192⟩ ⟨66752,67712⟩ false (.cut (.cut (.leaf [⟨63191,65009⟩,⟨62109,64586⟩,⟨67712,67952⟩,⟨67172,67232⟩,⟨64009,64440⟩,⟨62658,63363⟩,⟨67712,67367⟩]) (.leaf [⟨62961,64774⟩,⟨62115,64593⟩,⟨67952,68192⟩,⟨67289,67232⟩])) (.cut (.leaf [⟨63500,65299⟩,⟨61395,63814⟩,⟨67712,67952⟩,⟨67851,67712⟩]) (.leaf [⟨63274,65068⟩,⟨61397,63816⟩,⟨67952,68192⟩,⟨67965,67712⟩]))) (by decide +kernel)

private theorem cover164 : rect ⟨68192,68672⟩ ⟨66752,67712⟩ :=
  tree_ok ⟨68192,68672⟩ ⟨66752,67712⟩ false (.cut (.cut (.leaf [⟨62729,64538⟩,⟨62124,64605⟩,⟨68192,68432⟩,⟨67402,67232⟩]) (.leaf [⟨62496,64301⟩,⟨62135,64619⟩,⟨68432,68672⟩,⟨67515,67232⟩])) (.leaf [⟨62820,64838⟩,⟨61184,64051⟩,⟨68192,68672⟩,⟨67541,67712⟩,⟨63418,64430⟩,⟨61571,63156⟩,⟨68192,68672⟩,⟨68296,67712⟩])) (by decide +kernel)

private theorem cover165 : rect ⟨67712,68672⟩ ⟨66752,67712⟩ :=
  cutX cover163 cover164

private theorem cover166 : rect ⟨67712,68672⟩ ⟨65792,67712⟩ :=
  cutY cover162 cover165

private theorem cover167 : rect ⟨68672,69152⟩ ⟨65792,66752⟩ :=
  tree_ok ⟨68672,69152⟩ ⟨65792,66752⟩ false (.cut (.cut (.leaf [⟨61610,63450⟩,⟨63658,66272⟩,⟨68672,68912⟩,⟨66223,66272⟩,⟨62461,62870⟩,⟨64244,64130⟩]) (.leaf [⟨61366,63201⟩,⟨63687,66303⟩,⟨68912,69152⟩,⟨66338,66272⟩])) (.cut (.leaf [⟨61936,63756⟩,⟨62897,65446⟩,⟨68672,68912⟩,⟨66937,66752⟩]) (.leaf [⟨61696,63512⟩,⟨62919,65472⟩,⟨68912,69152⟩,⟨67049,66752⟩]))) (by decide +kernel)

private theorem cover168 : rect ⟨69152,69632⟩ ⟨65792,66752⟩ :=
  tree_ok ⟨69152,69632⟩ ⟨65792,66752⟩ false (.cut (.cut (.leaf [⟨61120,62951⟩,⟨63719,66339⟩,⟨69152,69392⟩,⟨66451,66272⟩]) (.leaf [⟨60874,62701⟩,⟨63752,66377⟩,⟨69392,69632⟩,⟨66564,66272⟩])) (.leaf [⟨61216,63268⟩,⟨62727,65755⟩,⟨69152,69632⟩,⟨66633,66752⟩,⟨61923,62794⟩,⟨63200,64368⟩,⟨69152,69632⟩,⟨67781,66752⟩])) (by decide +kernel)

private theorem cover169 : rect ⟨68672,69632⟩ ⟨65792,66752⟩ :=
  cutX cover167 cover168

private theorem cover170 : rect ⟨68672,69632⟩ ⟨66752,67712⟩ :=
  tree_ok ⟨68672,69632⟩ ⟨66752,67712⟩ true (.cut (.cut (.leaf [⟨62029,64063⟩,⟨61933,64877⟩,⟨68672,69152⟩,⟨67097,67232⟩,⟨62701,63609⟩,⟨62375,63852⟩,⟨68672,69152⟩,⟨67953,67232⟩]) (.leaf [⟨62362,64373⟩,⟨61198,64070⟩,⟨68672,69152⟩,⟨67773,67712⟩])) (.cut (.leaf [⟨61558,63586⟩,⟨61968,64919⟩,⟨69152,69632⟩,⟨67328,67232⟩]) (.leaf [⟨61902,63906⟩,⟨61221,64099⟩,⟨69152,69632⟩,⟨68001,67712⟩]))) (by decide +kernel)

private theorem cover171 : rect ⟨68672,69632⟩ ⟨65792,67712⟩ :=
  cutY cover169 cover170

private theorem cover172 : rect ⟨67712,69632⟩ ⟨65792,67712⟩ :=
  cutX cover166 cover171

private theorem cover173 : rect ⟨67712,68672⟩ ⟨67712,69632⟩ :=
  tree_ok ⟨67712,68672⟩ ⟨67712,69632⟩ false (.cut (.cut (.leaf [⟨63592,65591⟩,⟨60478,63270⟩,⟨67712,68192⟩,⟨67973,68192⟩,⟨64093,65245⟩,⟨60799,62534⟩,⟨67712,68192⟩,⟨68600,68192⟩]) (.cut (.leaf [⟨63146,65140⟩,⟨60472,63268⟩,⟨68192,68672⟩,⟨68202,68192⟩]) (.leaf [⟨63474,65446⟩,⟨59768,62498⟩,⟨68192,68672⟩,⟨68845,68672⟩]))) (.leaf [⟨64393,65264⟩,⟨60403,61609⟩,⟨67712,67244⟩])) (by decide +kernel)

private theorem cover174 : rect ⟨68672,69632⟩ ⟨67712,69632⟩ :=
  tree_ok ⟨68672,69632⟩ ⟨67712,69632⟩ false (.cut (.cut (.cut (.leaf [⟨62699,64685⟩,⟨60474,63274⟩,⟨68672,69152⟩,⟨68430,68192⟩]) (.leaf [⟨63036,65000⟩,⟨59760,62493⟩,⟨68672,69152⟩,⟨69068,68672⟩])) (.leaf [⟨61680,65165⟩,⟨59198,63873⟩,⟨69152,69632⟩,⟨68185,68672⟩,⟨62581,64561⟩,⟨59751,62516⟩,⟨69152,69632⟩,⟨69276,68672⟩])) (.cut (.leaf [⟨63376,65318⟩,⟨59057,61723⟩,⟨68672,69152⟩,⟨69690,69152⟩]) (.leaf [⟨62390,65804⟩,⟨57815,62263⟩,⟨69152,69632⟩,⟨69476,69632⟩,⟨63907,64816⟩,⟨58980,60081⟩,⟨69152,67220⟩]))) (by decide +kernel)

private theorem cover175 : rect ⟨67712,69632⟩ ⟨67712,69632⟩ :=
  cutX cover173 cover174

private theorem cover176 : rect ⟨67712,69632⟩ ⟨65792,69632⟩ :=
  cutY cover172 cover175

private theorem cover177 : rect ⟨65792,69632⟩ ⟨65792,69632⟩ :=
  cutX cover159 cover176

private theorem cover178 : rect ⟨65792,69632⟩ ⟨61952,69632⟩ :=
  cutY cover124 cover177

private theorem cover179 : rect ⟨61952,69632⟩ ⟨61952,69632⟩ :=
  cutX cover7 cover178

private theorem cover180 : rect ⟨61952,69632⟩ ⟨54272,69632⟩ :=
  cutY cover6 cover179

private theorem cover181 : rect ⟨54272,69632⟩ ⟨54272,69632⟩ :=
  cutX cover5 cover180

private theorem cover182 : rect ⟨54272,69632⟩ ⟨38912,69632⟩ :=
  cutY cover4 cover181

private theorem cover183 : rect ⟨38912,69632⟩ ⟨38912,69632⟩ :=
  cutX cover3 cover182

private theorem cover184 : rect ⟨38912,69632⟩ ⟨8192,69632⟩ :=
  cutY cover2 cover183

private theorem cover185 : rect ⟨8192,69632⟩ ⟨8192,69632⟩ :=
  cutX cover1 cover184

private theorem cover186 : rect ⟨8192,38912⟩ ⟨69632,131072⟩ :=
  tree_ok ⟨8192,38912⟩ ⟨69632,131072⟩ false (.leaf []) (by decide +kernel)

private theorem cover187 : rect ⟨38912,54272⟩ ⟨69632,100352⟩ :=
  tree_ok ⟨38912,54272⟩ ⟨69632,100352⟩ false (.leaf []) (by decide +kernel)

private theorem cover188 : rect ⟨54272,61952⟩ ⟨69632,84992⟩ :=
  tree_ok ⟨54272,61952⟩ ⟨69632,84992⟩ false (.leaf []) (by decide +kernel)

private theorem cover189 : rect ⟨61952,69632⟩ ⟨69632,77312⟩ :=
  tree_ok ⟨61952,69632⟩ ⟨69632,77312⟩ true (.cut (.leaf []) (.cut (.cut (.leaf []) (.cut (.cut (.leaf []) (.leaf [⟨64203,65049⟩,⟨59274,60088⟩,⟨68672,66257⟩])) (.leaf []))) (.leaf []))) (by decide +kernel)

private theorem cover190 : rect ⟨61952,69632⟩ ⟨77312,84992⟩ :=
  tree_ok ⟨61952,69632⟩ ⟨77312,84992⟩ true (.leaf []) (by decide +kernel)

private theorem cover191 : rect ⟨61952,69632⟩ ⟨69632,84992⟩ :=
  cutY cover189 cover190

private theorem cover192 : rect ⟨54272,69632⟩ ⟨69632,84992⟩ :=
  cutX cover188 cover191

private theorem cover193 : rect ⟨54272,69632⟩ ⟨84992,100352⟩ :=
  tree_ok ⟨54272,69632⟩ ⟨84992,100352⟩ true (.leaf []) (by decide +kernel)

private theorem cover194 : rect ⟨54272,69632⟩ ⟨69632,100352⟩ :=
  cutY cover192 cover193

private theorem cover195 : rect ⟨38912,69632⟩ ⟨69632,100352⟩ :=
  cutX cover187 cover194

private theorem cover196 : rect ⟨38912,69632⟩ ⟨100352,131072⟩ :=
  tree_ok ⟨38912,69632⟩ ⟨100352,131072⟩ true (.leaf []) (by decide +kernel)

private theorem cover197 : rect ⟨38912,69632⟩ ⟨69632,131072⟩ :=
  cutY cover195 cover196

private theorem cover198 : rect ⟨8192,69632⟩ ⟨69632,131072⟩ :=
  cutX cover186 cover197

private theorem cover199 : rect ⟨8192,69632⟩ ⟨8192,131072⟩ :=
  cutY cover185 cover198

private theorem cover200 : rect ⟨69632,100352⟩ ⟨8192,38912⟩ :=
  tree_ok ⟨69632,100352⟩ ⟨8192,38912⟩ true (.leaf [⟨47074,100352⟩,⟨47074,100352⟩,⟨69632,100352⟩,⟨36992,38912⟩,⟨47074,22230⟩]) (by decide +kernel)

private theorem cover201 : rect ⟨69632,84992⟩ ⟨38912,54272⟩ :=
  tree_ok ⟨69632,84992⟩ ⟨38912,54272⟩ true (.cut (.leaf [⟨56865,77312⟩,⟨56865,77312⟩,⟨69632,77312⟩,⟨51628,54272⟩,⟨56865,57819⟩,⟨76035,77312⟩,⟨76035,77312⟩,⟨62644,54272⟩]) (.leaf [⟨47052,63892⟩,⟨62591,84992⟩,⟨77312,84992⟩,⟨55779,54272⟩])) (by decide +kernel)

private theorem cover202 : rect ⟨69632,73472⟩ ⟨54272,58112⟩ :=
  tree_ok ⟨69632,73472⟩ ⟨54272,58112⟩ true (.leaf [⟨58803,62954⟩,⟨68628,73472⟩,⟨69632,73472⟩,⟨57180,58112⟩,⟨58803,57564⟩]) (by decide +kernel)

private theorem cover203 : rect ⟨69632,73472⟩ ⟨58112,61952⟩ :=
  tree_ok ⟨69632,73472⟩ ⟨58112,61952⟩ true (.cut (.cut (.leaf [⟨60019,60543⟩,⟨70932,71552⟩,⟨71399,71552⟩,⟨63740,60032⟩]) (.cut (.leaf [⟨59751,61757⟩,⟨68299,70592⟩,⟨69632,70592⟩,⟨62285,61952⟩]) (.leaf [⟨58158,60421⟩,⟨68872,71552⟩,⟨70592,71552⟩,⟨62246,61952⟩]))) (.cut (.leaf [⟨56923,57577⟩,⟨72637,73472⟩,⟨73853,73472⟩]) (.cut (.leaf [⟨56628,59067⟩,⟨69519,72512⟩,⟨71552,72512⟩,⟨62268,61952⟩]) (.leaf [⟨55159,57694⟩,⟨70243,73472⟩,⟨72512,73472⟩,⟨62347,61952⟩])))) (by decide +kernel)

private theorem cover204 : rect ⟨69632,73472⟩ ⟨54272,61952⟩ :=
  cutY cover202 cover203

private theorem cover205 : rect ⟨73472,77312⟩ ⟨54272,61952⟩ :=
  tree_ok ⟨73472,77312⟩ ⟨54272,61952⟩ false (.cut (.leaf [⟨53107,55572⟩,⟨73883,77312⟩,⟨73883,77312⟩,⟨58872,58112⟩]) (.cut (.cut (.leaf [⟨54060,54530⟩,⟨74741,73937⟩]) (.cut (.leaf [⟨53744,56302⟩,⟨71052,74432⟩,⟨73472,74432⟩,⟨62483,61952⟩]) (.leaf [⟨52385,54893⟩,⟨71946,75392⟩,⟨74432,75392⟩,⟨62672,61952⟩]))) (.leaf [⟨49815,55943⟩,⟨68843,77312⟩,⟨75392,77312⟩,⟨61510,61952⟩,⟨49815,51764⟩,⟨74401,72585⟩]))) (by decide +kernel)

private theorem cover206 : rect ⟨69632,77312⟩ ⟨54272,61952⟩ :=
  cutX cover204 cover205

private theorem cover207 : rect ⟨69632,70592⟩ ⟨61952,62912⟩ :=
  tree_ok ⟨69632,70592⟩ ⟨61952,62912⟩ true (.cut (.leaf [⟨59648,60882⟩,⟨68690,70112⟩,⟨69632,70112⟩,⟨63230,62912⟩]) (.leaf [⟨58839,60276⟩,⟨68909,70549⟩,⟨70112,70592⟩,⟨63218,62912⟩])) (by decide +kernel)

private theorem cover208 : rect ⟨69632,70592⟩ ⟨62912,63872⟩ :=
  tree_ok ⟨69632,70592⟩ ⟨62912,63872⟩ true (.cut (.cut (.leaf [⟨59196,60504⟩,⟨68596,69057⟩,⟨70656,70112⟩]) (.cut (.leaf [⟨59156,60827⟩,⟨67951,69249⟩,⟨69632,69872⟩,⟨64258,63872⟩]) (.leaf [⟨58751,60546⟩,⟨68033,69453⟩,⟨69872,70112⟩,⟨64254,63872⟩]))) (.cut (.leaf [⟨58394,59926⟩,⟨68787,69427⟩,⟨70911,70592⟩]) (.leaf [⟨58065,60262⟩,⟨67889,70271⟩,⟨70112,70592⟩,⟨63457,63872⟩,⟨58220,60173⟩,⟨67989,69634⟩,⟨70112,70592⟩,⟨64001,63872⟩]))) (by decide +kernel)

private theorem cover209 : rect ⟨69632,70592⟩ ⟨61952,63872⟩ :=
  cutY cover207 cover208

private theorem cover210 : rect ⟨70592,71552⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨70592,71552⟩ ⟨61952,63872⟩ false (.cut (.cut (.leaf [⟨58047,59666⟩,⟨69143,70890⟩,⟨70592,71072⟩,⟨63305,62912⟩]) (.leaf [⟨57270,59052⟩,⟨69394,71217⟩,⟨71072,71552⟩,⟨63414,62912⟩])) (.cut (.cut (.leaf [⟨57608,59343⟩,⟨68994,69781⟩,⟨71212,71072⟩]) (.leaf [⟨57505,59693⟩,⟨68073,70163⟩,⟨70592,71072⟩,⟨63918,63872⟩])) (.cut (.leaf [⟨56837,58757⟩,⟨69214,70125⟩,⟨71543,71552⟩,⟨65193,63392⟩]) (.leaf [⟨56941,59120⟩,⟨68272,70061⟩,⟨71072,71552⟩,⟨64371,63872⟩])))) (by decide +kernel)

private theorem cover211 : rect ⟨69632,71552⟩ ⟨61952,63872⟩ :=
  cutX cover209 cover210

private theorem cover212 : rect ⟨69632,70592⟩ ⟨63872,64832⟩ :=
  tree_ok ⟨69632,70592⟩ ⟨63872,64832⟩ true (.cut (.cut (.cut (.leaf [⟨59245,61151⟩,⟨67087,69175⟩,⟨69632,69872⟩,⟨64323,64352⟩,⟨60162,60534⟩,⟨67771,65403⟩]) (.leaf [⟨58974,60875⟩,⟨67161,69101⟩,⟨69872,70112⟩,⟨64558,64352⟩])) (.cut (.leaf [⟨59590,61474⟩,⟨66241,68579⟩,⟨69632,69872⟩,⟨64840,64832⟩]) (.leaf [⟨59325,61205⟩,⟨66304,68500⟩,⟨69872,70112⟩,⟨65073,64832⟩]))) (.cut (.leaf [⟨58429,60598⟩,⟨67009,69608⟩,⟨70112,70592⟩,⟨64023,64352⟩,⟨58736,60394⟩,⟨67235,68283⟩,⟨70112,70592⟩,⟨65139,64352⟩]) (.leaf [⟨58793,60934⟩,⟨66146,68966⟩,⟨70112,70592⟩,⟨64566,64832⟩,⟨59224,60648⟩,⟨66458,67147⟩,⟨70112,70592⟩,⟨66078,64832⟩]))) (by decide +kernel)

private theorem cover213 : rect ⟨69632,70592⟩ ⟨64832,65792⟩ :=
  tree_ok ⟨69632,70592⟩ ⟨64832,65792⟩ true (.cut (.cut (.cut (.leaf [⟨59936,61798⟩,⟨65410,68005⟩,⟨69632,69872⟩,⟨65333,65312⟩]) (.leaf [⟨59676,61535⟩,⟨65465,67920⟩,⟨69872,70112⟩,⟨65566,65312⟩])) (.cut (.leaf [⟨60281,62123⟩,⟨64592,67290⟩,⟨69632,69872⟩,⟨65943,65792⟩]) (.leaf [⟨60027,61865⟩,⟨64640,67343⟩,⟨69872,70112⟩,⟨66052,65792⟩]))) (.cut (.leaf [⟨59156,61270⟩,⟨65300,68349⟩,⟨70112,70592⟩,⟨65084,65312⟩,⟨59660,60937⟩,⟨65657,66268⟩,⟨70112,70592⟩,⟨66794,65312⟩]) (.leaf [⟨59518,61606⟩,⟨64470,67686⟩,⟨70112,70592⟩,⟨65634,65792⟩,⟨60158,61187⟩,⟨64911,65180⟩,⟨70302,70592⟩,⟨68022,65792⟩]))) (by decide +kernel)

private theorem cover214 : rect ⟨69632,70592⟩ ⟨63872,65792⟩ :=
  cutY cover212 cover213

private theorem cover215 : rect ⟨70592,71552⟩ ⟨63872,64832⟩ :=
  tree_ok ⟨70592,71552⟩ ⟨63872,64832⟩ true (.cut (.cut (.leaf [⟨57882,60041⟩,⟨67173,69476⟩,⟨70592,71072⟩,⟨64492,64352⟩]) (.leaf [⟨58257,60390⟩,⟨66291,68820⟩,⟨70592,71072⟩,⟨65035,64832⟩])) (.cut (.leaf [⟨57330,59481⟩,⟨67351,69353⟩,⟨71072,71552⟩,⟨64950,64352⟩]) (.leaf [⟨57718,59842⟩,⟨66449,68674⟩,⟨71072,71552⟩,⟨65499,64832⟩]))) (by decide +kernel)

private theorem cover216 : rect ⟨70592,71552⟩ ⟨64832,65792⟩ :=
  tree_ok ⟨70592,71552⟩ ⟨64832,65792⟩ true (.cut (.cut (.leaf [⟨58632,60737⟩,⟨65428,68182⟩,⟨70592,71072⟩,⟨65558,65312⟩]) (.leaf [⟨59005,61085⟩,⟨64581,67577⟩,⟨70592,71072⟩,⟨66049,65792⟩])) (.cut (.leaf [⟨58104,60202⟩,⟨65567,68023⟩,⟨71072,71552⟩,⟨66021,65312⟩]) (.leaf [⟨58489,60561⟩,⟨64702,67396⟩,⟨71072,71552⟩,⟨66519,65792⟩]))) (by decide +kernel)

private theorem cover217 : rect ⟨70592,71552⟩ ⟨63872,65792⟩ :=
  cutY cover215 cover216

private theorem cover218 : rect ⟨69632,71552⟩ ⟨63872,65792⟩ :=
  cutX cover214 cover217

private theorem cover219 : rect ⟨69632,71552⟩ ⟨61952,65792⟩ :=
  cutY cover211 cover218

private theorem cover220 : rect ⟨71552,72512⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨71552,72512⟩ ⟨61952,63872⟩ false (.cut (.cut (.leaf [⟨56510,58434⟩,⟨69660,71523⟩,⟨71552,72032⟩,⟨63553,62912⟩]) (.leaf [⟨55765,57812⟩,⟨69943,71809⟩,⟨72032,72512⟩,⟨63719,62912⟩])) (.cut (.cut (.leaf [⟨56082,58166⟩,⟨69451,70448⟩,⟨71930,72032⟩,⟨65128,63392⟩]) (.leaf [⟨56373,58542⟩,⟨68487,69958⟩,⟨71552,72032⟩,⟨64825,63872⟩])) (.cut (.leaf [⟨55384,57572⟩,⟨69704,70648⟩,⟨72522,72512⟩]) (.leaf [⟨55801,57962⟩,⟨68713,69864⟩,⟨72032,72512⟩,⟨65271,63872⟩])))) (by decide +kernel)

private theorem cover221 : rect ⟨72512,73472⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨72512,73472⟩ ⟨61952,63872⟩ false (.cut (.leaf [⟨54317,57185⟩,⟨69786,73472⟩,⟨72512,73472⟩,⟨62347,62912⟩,⟨54317,56675⟩,⟨70415,71965⟩,⟨72512,73472⟩,⟨63534,62912⟩]) (.cut (.leaf [⟨54245,57982⟩,⟨68239,72992⟩,⟨72512,72992⟩,⟨63176,63872⟩,⟨54783,57647⟩,⟨68634,71916⟩,⟨72512,72992⟩,⟨64037,63872⟩]) (.leaf [⟨53666,57380⟩,⟨68503,73472⟩,⟨72992,73472⟩,⟨63221,63872⟩,⟨54296,56996⟩,⟨68966,71390⟩,⟨72992,73472⟩,⟨64854,63872⟩]))) (by decide +kernel)

private theorem cover222 : rect ⟨71552,73472⟩ ⟨61952,63872⟩ :=
  cutX cover220 cover221

private theorem cover223 : rect ⟨71552,72512⟩ ⟨63872,64832⟩ :=
  tree_ok ⟨71552,72512⟩ ⟨63872,64832⟩ true (.cut (.cut (.leaf [⟨56775,58917⟩,⟨67543,69230⟩,⟨71552,72032⟩,⟨65408,64352⟩]) (.leaf [⟨57175,59290⟩,⟨66621,68531⟩,⟨71552,72032⟩,⟨65961,64832⟩])) (.cut (.leaf [⟨56216,58349⟩,⟨67750,69110⟩,⟨72032,72512⟩,⟨65861,64352⟩]) (.leaf [⟨56628,58735⟩,⟨66805,68391⟩,⟨72032,72512⟩,⟨66418,64832⟩]))) (by decide +kernel)

private theorem cover224 : rect ⟨71552,72512⟩ ⟨64832,65792⟩ :=
  tree_ok ⟨71552,72512⟩ ⟨64832,65792⟩ true (.cut (.cut (.leaf [⟨57573,59662⟩,⟨65719,67860⟩,⟨71552,72032⟩,⟨66487,65312⟩]) (.leaf [⟨57970,60034⟩,⟨64836,67218⟩,⟨71552,72032⟩,⟨66985,65792⟩])) (.leaf [⟨56495,60095⟩,⟨64342,69920⟩,⟨72032,72512⟩,⟨65227,65792⟩,⟨57278,59607⟩,⟨64868,67772⟩,⟨72032,72512⟩,⟨66893,65792⟩])) (by decide +kernel)

private theorem cover225 : rect ⟨71552,72512⟩ ⟨63872,65792⟩ :=
  cutY cover223 cover224

private theorem cover226 : rect ⟨72512,73472⟩ ⟨63872,65792⟩ :=
  tree_ok ⟨72512,73472⟩ ⟨63872,65792⟩ false (.cut (.cut (.cut (.leaf [⟨55653,57777⟩,⟨67970,68991⟩,⟨72512,72992⟩,⟨66313,64352⟩]) (.leaf [⟨56077,58176⟩,⟨67004,68252⟩,⟨72512,72992⟩,⟨66873,64832⟩])) (.cut (.leaf [⟨55087,57201⟩,⟨68206,68873⟩,⟨72992,73472⟩,⟨66765,64352⟩]) (.leaf [⟨55524,57613⟩,⟨67217,68110⟩,⟨72992,73472⟩,⟨67331,64832⟩]))) (.cut (.leaf [⟨55969,59548⟩,⟨64505,70111⟩,⟨72512,72992⟩,⟨65453,65792⟩,⟨57200,58800⟩,⟨65326,65657⟩,⟨72623,72992⟩,⟨68995,65792⟩]) (.leaf [⟨55439,58997⟩,⟨64682,70315⟩,⟨72992,73472⟩,⟨65678,65792⟩,⟨57117,58007⟩,⟨65786,63584⟩]))) (by decide +kernel)

private theorem cover227 : rect ⟨71552,73472⟩ ⟨63872,65792⟩ :=
  cutX cover225 cover226

private theorem cover228 : rect ⟨71552,73472⟩ ⟨61952,65792⟩ :=
  cutY cover222 cover227

private theorem cover229 : rect ⟨69632,73472⟩ ⟨61952,65792⟩ :=
  cutX cover219 cover228

private theorem cover230 : rect ⟨69632,70592⟩ ⟨65792,67712⟩ :=
  tree_ok ⟨69632,70592⟩ ⟨65792,67712⟩ false (.cut (.cut (.cut (.leaf [⟨60379,62449⟩,⟨63571,66690⟩,⟨69632,70112⟩,⟨66147,66272⟩,⟨61080,61986⟩,⟨64046,64649⟩,⟨69632,70112⟩,⟨67817,66272⟩]) (.leaf [⟨60731,62776⟩,⟨62786,65823⟩,⟨69632,70112⟩,⟨66862,66752⟩])) (.cut (.leaf [⟨59881,61943⟩,⟨63655,66785⟩,⟨70112,70592⟩,⟨66374,66272⟩]) (.leaf [⟨60243,62281⟩,⟨62854,65903⟩,⟨70112,70592⟩,⟨67088,66752⟩]))) (.cut (.leaf [⟨60512,64053⟩,⟨60662,65587⟩,⟨69632,70112⟩,⟨67056,67712⟩,⟨61098,63660⟩,⟨61036,64662⟩,⟨69632,70112⟩,⟨67807,67712⟩]) (.leaf [⟨60044,63569⟩,⟨60707,65645⟩,⟨70112,70592⟩,⟨67295,67712⟩,⟨61092,62882⟩,⟨61371,63998⟩,⟨70112,70592⟩,⟨68599,67712⟩]))) (by decide +kernel)

private theorem cover231 : rect ⟨70592,71552⟩ ⟨65792,67712⟩ :=
  tree_ok ⟨70592,71552⟩ ⟨65792,67712⟩ false (.cut (.cut (.leaf [⟨58815,62395⟩,⟨62316,67532⟩,⟨70592,71072⟩,⟨66085,66752⟩,⟨59387,62020⟩,⟨62692,66586⟩,⟨70592,71072⟩,⟨66844,66752⟩]) (.leaf [⟨58321,61882⟩,⟨62410,67645⟩,⟨71072,71552⟩,⟨66322,66752⟩,⟨59356,61220⟩,⟨63086,65829⟩,⟨71072,71552⟩,⟨67742,66752⟩])) (.cut (.leaf [⟨59574,63081⟩,⟨60764,65713⟩,⟨70592,71072⟩,⟨67535,67712⟩,⟨61086,62115⟩,⟨61709,63171⟩,⟨70592,71072⟩,⟨69495,67712⟩]) (.leaf [⟨59100,62591⟩,⟨60829,65794⟩,⟨71072,71552⟩,⟨67769,67712⟩]))) (by decide +kernel)

private theorem cover232 : rect ⟨69632,71552⟩ ⟨65792,67712⟩ :=
  cutX cover230 cover231

private theorem cover233 : rect ⟨69632,70592⟩ ⟨67712,69632⟩ :=
  tree_ok ⟨69632,70592⟩ ⟨67712,69632⟩ false (.cut (.cut (.leaf [⟨61235,64704⟩,⟨59211,63893⟩,⟨69632,70112⟩,⟨68422,68672⟩,⟨62589,63818⟩,⟨60034,61862⟩,⟨69632,70112⟩,⟨70014,68672⟩]) (.leaf [⟨60786,64240⟩,⟨59234,63924⟩,⟨70112,70592⟩,⟨68657,68672⟩,⟨62591,63089⟩,⟨60314,61227⟩,⟨70112,68804⟩])) (.cut (.leaf [⟨61963,65362⟩,⟨57807,62259⟩,⟨69632,70112⟩,⟨69707,69632⟩]) (.leaf [⟨61533,64918⟩,⟨57807,62265⟩,⟨70112,70592⟩,⟨69934,69632⟩]))) (by decide +kernel)

private theorem cover234 : rect ⟨70592,71552⟩ ⟨67712,69632⟩ :=
  tree_ok ⟨70592,71552⟩ ⟨67712,69632⟩ false (.cut (.cut (.leaf [⟨60336,63772⟩,⟨59266,63963⟩,⟨70592,71072⟩,⟨68893,68672⟩]) (.leaf [⟨59882,63302⟩,⟨59304,64013⟩,⟨71072,71552⟩,⟨69124,68672⟩])) (.leaf [⟨60665,64470⟩,⟨57427,62727⟩,⟨70592,71552⟩,⟨69193,69632⟩,⟨61648,63854⟩,⟨57982,61262⟩,⟨70592,71552⟩,⟨70258,69632⟩])) (by decide +kernel)

private theorem cover235 : rect ⟨69632,71552⟩ ⟨67712,69632⟩ :=
  cutX cover233 cover234

private theorem cover236 : rect ⟨69632,71552⟩ ⟨65792,69632⟩ :=
  cutY cover232 cover235

private theorem cover237 : rect ⟨71552,72512⟩ ⟨65792,67712⟩ :=
  tree_ok ⟨71552,72512⟩ ⟨65792,67712⟩ false (.cut (.cut (.leaf [⟨57823,61366⟩,⟨62516,67770⟩,⟨71552,72032⟩,⟨66557,66752⟩,⟨59319,60433⟩,⟨63481,63786⟩,⟨71687,71689⟩,⟨70259,66752⟩]) (.leaf [⟨57322,60847⟩,⟨62632,67907⟩,⟨72032,72512⟩,⟨66790,66752⟩])) (.cut (.leaf [⟨58624,62096⟩,⟨60905,65882⟩,⟨71552,72032⟩,⟨68007,67712⟩]) (.leaf [⟨58144,61599⟩,⟨60990,65984⟩,⟨72032,72512⟩,⟨68239,67712⟩]))) (by decide +kernel)

private theorem cover238 : rect ⟨72512,73472⟩ ⟨65792,67712⟩ :=
  tree_ok ⟨72512,73472⟩ ⟨65792,67712⟩ false (.cut (.cut (.leaf [⟨56818,60323⟩,⟨62760,68056⟩,⟨72512,72992⟩,⟨67021,66752⟩]) (.leaf [⟨56311,59796⟩,⟨62900,68217⟩,⟨72992,73472⟩,⟨67252,66752⟩])) (.leaf [⟨57175,61098⟩,⟨60687,66658⟩,⟨72512,73472⟩,⟨67517,67712⟩,⟨58652,60220⟩,⟨61572,63161⟩,⟨72512,73472⟩,⟨69975,67712⟩])) (by decide +kernel)

private theorem cover239 : rect ⟨71552,73472⟩ ⟨65792,67712⟩ :=
  cutX cover237 cover238

private theorem cover240 : rect ⟨71552,73472⟩ ⟨67712,69632⟩ :=
  tree_ok ⟨71552,73472⟩ ⟨67712,69632⟩ true (.cut (.cut (.leaf [⟨58965,62829⟩,⟨58961,64573⟩,⟨71552,72512⟩,⟨68397,68672⟩,⟨60271,62030⟩,⟨59720,62540⟩,⟨71552,72512⟩,⟨69853,68672⟩]) (.leaf [⟨59786,63565⟩,⟨57474,62796⟩,⟨71552,72512⟩,⟨69672,69632⟩])) (.cut (.leaf [⟨58036,61872⟩,⟨59090,64738⟩,⟨72512,73472⟩,⟨68883,68672⟩]) (.leaf [⟨58895,62648⟩,⟨57554,62901⟩,⟨72512,73472⟩,⟨70153,69632⟩]))) (by decide +kernel)

private theorem cover241 : rect ⟨71552,73472⟩ ⟨65792,69632⟩ :=
  cutY cover239 cover240

private theorem cover242 : rect ⟨69632,73472⟩ ⟨65792,69632⟩ :=
  cutX cover236 cover241

private theorem cover243 : rect ⟨69632,73472⟩ ⟨61952,69632⟩ :=
  cutY cover229 cover242

private theorem cover244 : rect ⟨73472,75392⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨73472,75392⟩ ⟨61952,63872⟩ true (.cut (.cut (.leaf [⟨52924,55919⟩,⟨70446,74432⟩,⟨73472,74432⟩,⟨62483,62912⟩,⟨52924,55269⟩,⟨71273,71694⟩,⟨75394,74432⟩]) (.cut (.leaf [⟨53082,56773⟩,⟨68787,73952⟩,⟨73472,73952⟩,⟨63279,63872⟩,⟨53832,56330⟩,⟨69328,70727⟩,⟨73472,73952⟩,⟨65756,63872⟩]) (.leaf [⟨52495,56163⟩,⟨69086,74432⟩,⟨73952,74432⟩,⟨63350,63872⟩,⟨53390,55647⟩,⟨69726,69919⟩,⟨75053,74432⟩]))) (.cut (.leaf [⟨51585,54637⟩,⟨71181,74770⟩,⟨74432,75392⟩,⟨63140,62912⟩]) (.cut (.leaf [⟨51904,55549⟩,⟨69402,74578⟩,⟨74432,74912⟩,⟨63691,63872⟩,⟨53498,54664⟩,⟨70524,66397⟩]) (.leaf [⟨51310,54930⟩,⟨69737,74560⟩,⟨74912,75392⟩,⟨64160,63872⟩])))) (by decide +kernel)

private theorem cover245 : rect ⟨73472,74432⟩ ⟨63872,65792⟩ :=
  tree_ok ⟨73472,74432⟩ ⟨63872,65792⟩ false (.cut (.cut (.leaf [⟨54001,57613⟩,⟨66780,72671⟩,⟨73472,73952⟩,⟨64276,64832⟩,⟨54813,57135⟩,⟨67339,68687⟩,⟨73472,73952⟩,⟨67266,64832⟩]) (.leaf [⟨53439,57030⟩,⟨67028,72598⟩,⟨73952,74432⟩,⟨64754,64832⟩,⟨55216,56025⟩,⟨68230,64135⟩])) (.cut (.leaf [⟨54905,58443⟩,⟨64871,70535⟩,⟨73472,73952⟩,⟨65900,65792⟩]) (.leaf [⟨54368,57886⟩,⟨65073,70771⟩,⟨73952,74432⟩,⟨66118,65792⟩]))) (by decide +kernel)

private theorem cover246 : rect ⟨74432,75392⟩ ⟨63872,65792⟩ :=
  tree_ok ⟨74432,75392⟩ ⟨63872,65792⟩ false (.cut (.cut (.leaf [⟨52874,56443⟩,⟨67291,72518⟩,⟨74432,74912⟩,⟨65239,64832⟩]) (.leaf [⟨52306,55852⟩,⟨67570,72438⟩,⟨74912,75392⟩,⟨65723,64832⟩])) (.leaf [⟨53283,57324⟩,⟨64875,71746⟩,⟨74432,75392⟩,⟨65361,65792⟩,⟨54332,56740⟩,⟨65543,66942⟩,⟨74432,75392⟩,⟨68699,65792⟩])) (by decide +kernel)

private theorem cover247 : rect ⟨73472,75392⟩ ⟨63872,65792⟩ :=
  cutX cover245 cover246

private theorem cover248 : rect ⟨73472,75392⟩ ⟨61952,65792⟩ :=
  cutY cover244 cover247

private theorem cover249 : rect ⟨75392,77312⟩ ⟨61952,63872⟩ :=
  tree_ok ⟨75392,77312⟩ ⟨61952,63872⟩ true (.cut (.cut (.leaf [⟨50297,53337⟩,⟨71999,74919⟩,⟨75392,76352⟩,⟨63960,62912⟩]) (.cut (.leaf [⟨50711,54308⟩,⟨70089,74547⟩,⟨75392,75872⟩,⟨64627,63872⟩]) (.leaf [⟨50109,53682⟩,⟨70462,74528⟩,⟨75872,76352⟩,⟨65100,63872⟩]))) (.leaf [⟨48318,54087⟩,⟨69065,77312⟩,⟨76352,77312⟩,⟨63206,63872⟩,⟨49494,52747⟩,⟨70820,72926⟩,⟨76352,77312⟩,⟨66268,63872⟩])) (by decide +kernel)

private theorem cover250 : rect ⟨75392,77312⟩ ⟨63872,65792⟩ :=
  tree_ok ⟨75392,77312⟩ ⟨63872,65792⟩ true (.cut (.cut (.leaf [⟨51158,55258⟩,⟨67438,74034⟩,⟨75392,76352⟩,⟨64596,64832⟩,⟨52615,54487⟩,⟨68393,66428⟩]) (.leaf [⟨52185,56191⟩,⟨65350,71872⟩,⟨75392,76352⟩,⟨66118,65792⟩])) (.cut (.leaf [⟨49996,54057⟩,⟨68080,73947⟩,⟨76352,77312⟩,⟨65571,64832⟩]) (.leaf [⟨51073,55043⟩,⟨65884,71661⟩,⟨76352,77312⟩,⟨67118,65792⟩]))) (by decide +kernel)

private theorem cover251 : rect ⟨75392,77312⟩ ⟨61952,65792⟩ :=
  cutY cover249 cover250

private theorem cover252 : rect ⟨73472,77312⟩ ⟨61952,65792⟩ :=
  cutX cover248 cover251

private theorem cover253 : rect ⟨73472,75392⟩ ⟨65792,69632⟩ :=
  tree_ok ⟨73472,75392⟩ ⟨65792,69632⟩ false (.cut (.cut (.cut (.leaf [⟨55285,59266⟩,⟨62644,69029⟩,⟨73472,74432⟩,⟨66519,66752⟩,⟨56707,58447⟩,⟨63521,64174⟩,⟨73676,74432⟩,⟨70255,66752⟩]) (.leaf [⟨56192,60086⟩,⟨60912,66938⟩,⟨73472,74432⟩,⟨68000,67712⟩])) (.cut (.leaf [⟨54247,58196⟩,⟨62984,69442⟩,⟨74432,75392⟩,⟨66991,66752⟩]) (.leaf [⟨55197,59061⟩,⟨61180,67265⟩,⟨74432,75392⟩,⟨68482,67712⟩]))) (.cut (.leaf [⟨56192,62785⟩,⟨56687,65989⟩,⟨73472,74432⟩,⟨68657,69632⟩,⟨57963,61735⟩,⟨57652,63091⟩,⟨73472,74432⟩,⟨70605,69632⟩]) (.leaf [⟨55277,61803⟩,⟨56855,66215⟩,⟨74432,75392⟩,⟨69185,69632⟩,⟨58044,60252⟩,⟨58319,61717⟩,⟨74432,75392⟩,⟨72068,69632⟩]))) (by decide +kernel)

private theorem cover254 : rect ⟨75392,77312⟩ ⟨65792,69632⟩ :=
  tree_ok ⟨75392,77312⟩ ⟨65792,69632⟩ false (.cut (.cut (.leaf [⟨52349,59045⟩,⟨60428,71043⟩,⟨75392,76352⟩,⟨66690,67712⟩,⟨54071,58086⟩,⟨61426,67855⟩,⟨75392,76352⟩,⟨68826,67712⟩]) (.leaf [⟨51329,57946⟩,⟨60811,71544⟩,⟨76352,77312⟩,⟨67196,67712⟩,⟨54026,56537⟩,⟨62325,63815⟩,⟨76352,77312⟩,⟨72057,67712⟩])) (.cut (.leaf [⟨54350,60808⟩,⟨57058,66487⟩,⟨75392,76352⟩,⟨69713,69632⟩]) (.leaf [⟨53412,59800⟩,⟨57300,66805⟩,⟨76352,77312⟩,⟨70242,69632⟩]))) (by decide +kernel)

private theorem cover255 : rect ⟨73472,77312⟩ ⟨65792,69632⟩ :=
  cutX cover253 cover254

private theorem cover256 : rect ⟨73472,77312⟩ ⟨61952,69632⟩ :=
  cutY cover252 cover255

private theorem cover257 : rect ⟨69632,77312⟩ ⟨61952,69632⟩ :=
  cutX cover243 cover256

private theorem cover258 : rect ⟨69632,77312⟩ ⟨54272,69632⟩ :=
  cutY cover206 cover257

private theorem cover259 : rect ⟨77312,84992⟩ ⟨54272,61952⟩ :=
  tree_ok ⟨77312,84992⟩ ⟨54272,61952⟩ true (.cut (.cut (.leaf [⟨48200,47793⟩]) (.cut (.leaf [⟨47430,52734⟩,⟨71262,79232⟩,⟨77312,79232⟩,⟨62248,61952⟩]) (.leaf [⟨45213,49445⟩,⟨74205,81152⟩,⟨79232,81152⟩,⟨63161,61952⟩]))) (.leaf [⟨41219,49897⟩,⟨70210,84992⟩,⟨81152,84992⟩,⟨62182,61952⟩])) (by decide +kernel)

private theorem cover260 : rect ⟨77312,79232⟩ ⟨61952,65792⟩ :=
  tree_ok ⟨77312,79232⟩ ⟨61952,65792⟩ false (.cut (.cut (.leaf [⟨47140,52754⟩,⟨69942,78272⟩,⟨77312,78272⟩,⟨63545,63872⟩,⟨48957,51168⟩,⟨72110,68819⟩]) (.leaf [⟨46004,51405⟩,⟨70907,79232⟩,⟨78272,79232⟩,⟨63931,63872⟩])) (.cut (.cut (.leaf [⟨48818,52841⟩,⟨68793,73845⟩,⟨77312,78272⟩,⟨66561,64832⟩]) (.leaf [⟨49946,53880⟩,⟨66482,71428⟩,⟨77312,78272⟩,⟨68133,65792⟩])) (.cut (.leaf [⟨47627,51610⟩,⟨69581,73698⟩,⟨78272,79232⟩,⟨67585,64832⟩]) (.leaf [⟨48806,52703⟩,⟨67143,71156⟩,⟨78272,79232⟩,⟨69174,65792⟩])))) (by decide +kernel)

private theorem cover261 : rect ⟨79232,81152⟩ ⟨61952,65792⟩ :=
  tree_ok ⟨79232,81152⟩ ⟨61952,65792⟩ false (.cut (.leaf [⟨43853,50040⟩,⟨71119,81152⟩,⟨79232,81152⟩,⟨63161,63872⟩,⟨44388,48974⟩,⟨72666,77965⟩,⟨79232,81152⟩,⟨65199,63872⟩]) (.cut (.leaf [⟨45761,52358⟩,⟨66777,79656⟩,⟨79232,80192⟩,⟨64718,65792⟩,⟨47427,51610⟩,⟨67745,72185⟩,⟨79232,80192⟩,⟨69442,65792⟩]) (.leaf [⟨44593,51097⟩,⟨67614,80765⟩,⟨80192,81152⟩,⟨65086,65792⟩,⟨46987,50104⟩,⟨68955,67410⟩]))) (by decide +kernel)

private theorem cover262 : rect ⟨77312,81152⟩ ⟨61952,65792⟩ :=
  cutX cover260 cover261

private theorem cover263 : rect ⟨77312,81152⟩ ⟨65792,69632⟩ :=
  tree_ok ⟨77312,81152⟩ ⟨65792,69632⟩ true (.cut (.cut (.cut (.leaf [⟨50295,56834⟩,⟨61239,72108⟩,⟨77312,78272⟩,⟨67696,67712⟩,⟨53961,55042⟩,⟨63233,59085⟩]) (.leaf [⟨49250,55708⟩,⟨61720,72735⟩,⟨78272,79232⟩,⟨68194,67712⟩])) (.leaf [⟨51500,58780⟩,⟨56882,68425⟩,⟨77312,79232⟩,⟨69137,69632⟩,⟨54176,57460⟩,⟨58188,62352⟩,⟨77312,79232⟩,⟨72566,69632⟩])) (.cut (.leaf [⟨47120,54568⟩,⟨61519,75102⟩,⟨79232,81152⟩,⟨66960,67712⟩,⟨49361,53561⟩,⟨62675,67184⟩,⟨79232,81152⟩,⟨71487,67712⟩]) (.leaf [⟨49542,56701⟩,⟨57572,69405⟩,⟨79232,81152⟩,⟨70268,69632⟩]))) (by decide +kernel)

private theorem cover264 : rect ⟨77312,81152⟩ ⟨61952,69632⟩ :=
  cutY cover262 cover263

private theorem cover265 : rect ⟨81152,84992⟩ ⟨61952,69632⟩ :=
  tree_ok ⟨81152,84992⟩ ⟨61952,69632⟩ false (.cut (.cut (.cut (.leaf [⟨41850,47258⟩,⟨73564,83072⟩,⟨81152,83072⟩,⟨64238,63872⟩]) (.cut (.leaf [⟨43411,49820⟩,⟨68537,81983⟩,⟨81152,82112⟩,⟨65432,65792⟩,⟨46492,48647⟩,⟨70189,62825⟩]) (.leaf [⟨42215,48528⟩,⟨69549,83072⟩,⟨82112,83072⟩,⟨65905,65792⟩]))) (.leaf [⟨38814,48583⟩,⟨67901,84992⟩,⟨83072,84992⟩,⟨65468,65792⟩,⟨42935,46208⟩,⟨71391,64333⟩])) (.cut (.leaf [⟨43980,56155⟩,⟨56788,78561⟩,⟨81152,83072⟩,⟨66969,69632⟩,⟨46153,55162⟩,⟨57811,73546⟩,⟨81152,83072⟩,⟨69826,69632⟩]) (.leaf [⟨41928,53777⟩,⟨57959,80501⟩,⟨83072,84992⟩,⟨68067,69632⟩,⟨46148,52150⟩,⟨59768,68876⟩,⟨83072,84992⟩,⟨74141,69632⟩]))) (by decide +kernel)

private theorem cover266 : rect ⟨77312,84992⟩ ⟨61952,69632⟩ :=
  cutX cover264 cover265

private theorem cover267 : rect ⟨77312,84992⟩ ⟨54272,69632⟩ :=
  cutY cover259 cover266

private theorem cover268 : rect ⟨69632,84992⟩ ⟨54272,69632⟩ :=
  cutX cover258 cover267

private theorem cover269 : rect ⟨69632,84992⟩ ⟨38912,69632⟩ :=
  cutY cover201 cover268

private theorem cover270 : rect ⟨84992,100352⟩ ⟨38912,54272⟩ :=
  tree_ok ⟨84992,100352⟩ ⟨38912,54272⟩ true (.leaf [⟨33751,0⟩]) (by decide +kernel)

private theorem cover271 : rect ⟨84992,100352⟩ ⟨54272,69632⟩ :=
  tree_ok ⟨84992,100352⟩ ⟨54272,69632⟩ true (.cut (.cut (.leaf [⟨34670,41327⟩,⟨77745,92672⟩,⟨84992,92672⟩,⟨61997,61952⟩]) (.cut (.cut (.leaf [⟨35530,45668⟩,⟨69112,88832⟩,⟨84992,88832⟩,⟨65065,65792⟩,⟨37102,43939⟩,⟨71831,78886⟩,⟨84992,88832⟩,⟨70175,65792⟩]) (.cut (.leaf [⟨39828,51344⟩,⟨59366,82832⟩,⟨84992,86912⟩,⟨69108,69632⟩,⟨46005,49376⟩,⟨61732,56008⟩]) (.leaf [⟨37682,48855⟩,⟨61041,85614⟩,⟨86912,88832⟩,⟨70073,69632⟩]))) (.leaf [⟨30846,48153⟩,⟨59365,92672⟩,⟨88832,92672⟩,⟨68448,69632⟩,⟨38183,45267⟩,⟨63149,63784⟩,⟨91751,89904⟩]))) (.leaf [⟨26306,44230⟩,⟨59683,100352⟩,⟨92672,100352⟩,⟨69933,69632⟩])) (by decide +kernel)

private theorem cover272 : rect ⟨84992,100352⟩ ⟨38912,69632⟩ :=
  cutY cover270 cover271

private theorem cover273 : rect ⟨69632,100352⟩ ⟨38912,69632⟩ :=
  cutX cover269 cover272

private theorem cover274 : rect ⟨69632,100352⟩ ⟨8192,69632⟩ :=
  cutY cover200 cover273

private theorem cover275 : rect ⟨100352,131072⟩ ⟨8192,69632⟩ :=
  tree_ok ⟨100352,131072⟩ ⟨8192,69632⟩ false (.leaf [⟨15420,0⟩]) (by decide +kernel)

private theorem cover276 : rect ⟨69632,131072⟩ ⟨8192,69632⟩ :=
  cutX cover274 cover275

private theorem cover277 : rect ⟨69632,71552⟩ ⟨69632,73472⟩ :=
  tree_ok ⟨69632,71552⟩ ⟨69632,73472⟩ false (.cut (.cut (.cut (.cut (.leaf [⟨63230,65117⟩,⟨57628,60172⟩,⟨69632,70112⟩,⟨71299,70112⟩]) (.leaf [⟨62285,65606⟩,⟨56423,60666⟩,⟨70112,70592⟩,⟨71135,70592⟩])) (.leaf [⟨64081,64906⟩,⟨58155,58565⟩,⟨69632,65148⟩])) (.cut (.leaf [⟨61453,65176⟩,⟨56033,61069⟩,⟨70592,71552⟩,⟨70396,70592⟩,⟨62880,64302⟩,⟨56795,59035⟩,⟨70592,70947⟩,⟨72701,70592⟩]) (.leaf [⟨62246,65893⟩,⟨54680,59471⟩,⟨70592,71552⟩,⟨71525,71552⟩,⟨63974,64856⟩,⟨56929,57110⟩,⟨70592,64376⟩]))) (.leaf [⟨64025,65616⟩,⟨56146,57830⟩,⟨69632,67749⟩])) (by decide +kernel)

private theorem cover278 : rect ⟨71552,73472⟩ ⟨69632,73472⟩ :=
  tree_ok ⟨71552,73472⟩ ⟨69632,73472⟩ false (.cut (.cut (.cut (.leaf [⟨60608,64309⟩,⟨56037,61089⟩,⟨71552,72512⟩,⟨70863,70592⟩]) (.leaf [⟨61435,65060⟩,⟨54646,59448⟩,⟨71552,72512⟩,⟨71977,71552⟩])) (.leaf [⟨58849,65270⟩,⟨53759,62083⟩,⟨72512,73472⟩,⟨70706,71552⟩,⟨60824,64095⟩,⟨54745,59154⟩,⟨72512,73472⟩,⟨72629,71552⟩])) (.cut (.leaf [⟨62268,65820⟩,⟨53300,57865⟩,⟨71552,72512⟩,⟨73023,72512⟩]) (.leaf [⟨60611,66816⟩,⟨51143,58661⟩,⟨72512,73472⟩,⟨72943,73472⟩,⟨63132,65378⟩,⟨52514,55244⟩,⟨72512,71559⟩]))) (by decide +kernel)

private theorem cover279 : rect ⟨69632,73472⟩ ⟨69632,73472⟩ :=
  cutX cover277 cover278

private theorem cover280 : rect ⟨69632,73472⟩ ⟨73472,77312⟩ :=
  tree_ok ⟨69632,73472⟩ ⟨73472,77312⟩ true (.leaf [⟨64098,67075⟩,⟨52717,56254⟩,⟨69632,72001⟩,⟨73472,73472⟩,⟨65257,67075⟩,⟨54942,55255⟩,⟨69632,61932⟩]) (by decide +kernel)

private theorem cover281 : rect ⟨69632,73472⟩ ⟨69632,77312⟩ :=
  cutY cover279 cover280

private theorem cover282 : rect ⟨73472,77312⟩ ⟨69632,73472⟩ :=
  tree_ok ⟨73472,77312⟩ ⟨69632,73472⟩ true (.cut (.cut (.cut (.leaf [⟨58017,64379⟩,⟨53800,62150⟩,⟨73472,74432⟩,⟨71219,71552⟩,⟨60941,62724⟩,⟨55220,57850⟩,⟨73472,74432⟩,⟨73906,71552⟩]) (.leaf [⟨57174,63476⟩,⟨53871,62254⟩,⟨74432,75392⟩,⟨71735,71552⟩])) (.cut (.leaf [⟨59842,65994⟩,⟨51112,58638⟩,⟨73472,74432⟩,⟨73428,73472⟩,⟨63248,64141⟩,⟨54053,54063⟩,⟨73472,64262⟩]) (.leaf [⟨59063,65162⟩,⟨51106,58645⟩,⟨74432,75392⟩,⟨73921,73472⟩]))) (.cut (.leaf [⟨55455,62561⟩,⟨53301,63366⟩,⟨75392,77312⟩,⟨70627,71552⟩,⟨57284,61582⟩,⟨54148,60479⟩,⟨75392,77312⟩,⟨72288,71552⟩]) (.leaf [⟨57476,64319⟩,⟨50490,59497⟩,⟨75392,77312⟩,⟨72836,73472⟩,⟨59802,63117⟩,⟨51451,56175⟩,⟨75392,77312⟩,⟨74621,73472⟩]))) (by decide +kernel)

private theorem cover283 : rect ⟨73472,77312⟩ ⟨73472,77312⟩ :=
  tree_ok ⟨73472,77312⟩ ⟨73472,77312⟩ true (.cut (.cut (.cut (.leaf [⟨62483,65865⟩,⟨50552,54692⟩,⟨73472,74432⟩,⟨75757,74432⟩]) (.leaf [⟨60959,66875⟩,⟨48528,55337⟩,⟨74432,75392⟩,⟨75811,75392⟩])) (.leaf [⟨64400,65836⟩,⟨52389,51712⟩])) (.cut (.leaf [⟨59490,66096⟩,⟨47881,55981⟩,⟨75392,77312⟩,⟨74722,75392⟩,⟨61724,64975⟩,⟨48707,53052⟩,⟨75392,77312⟩,⟨76206,75392⟩]) (.leaf [⟨61510,67901⟩,⟨45451,52764⟩,⟨75392,77312⟩,⟨76348,77312⟩,⟨63198,67074⟩,⟨46883,50711⟩,⟨75392,74904⟩]))) (by decide +kernel)

private theorem cover284 : rect ⟨73472,77312⟩ ⟨69632,77312⟩ :=
  cutY cover282 cover283

private theorem cover285 : rect ⟨69632,77312⟩ ⟨69632,77312⟩ :=
  cutX cover281 cover284

private theorem cover286 : rect ⟨69632,77312⟩ ⟨77312,84992⟩ :=
  tree_ok ⟨69632,77312⟩ ⟨77312,84992⟩ true (.leaf [⟨64916,70163⟩,⟨47889,52786⟩,⟨69632,74148⟩,⟨77312,77312⟩,⟨67143,70163⟩,⟨51948,51036⟩]) (by decide +kernel)

private theorem cover287 : rect ⟨69632,77312⟩ ⟨69632,84992⟩ :=
  cutY cover285 cover286

private theorem cover288 : rect ⟨77312,81152⟩ ⟨69632,77312⟩ :=
  tree_ok ⟨77312,81152⟩ ⟨69632,77312⟩ false (.cut (.cut (.cut (.leaf [⟨53693,60696⟩,⟨53608,63821⟩,⟨77312,79232⟩,⟨71766,71552⟩]) (.leaf [⟨55848,62600⟩,⟨50619,59711⟩,⟨77312,79232⟩,⟨73958,73472⟩])) (.leaf [⟨50751,62509⟩,⟨49493,65884⟩,⟨79232,81152⟩,⟨72182,73472⟩,⟨55319,60328⟩,⟨51283,58308⟩,⟨79232,81152⟩,⟨75962,73472⟩])) (.cut (.cut (.leaf [⟨57983,64508⟩,⟨47871,56009⟩,⟨77312,79232⟩,⟨75808,75392⟩]) (.leaf [⟨60113,66432⟩,⟨45330,52649⟩,⟨77312,79232⟩,⟨77384,77312⟩])) (.leaf [⟨55332,66480⟩,⟨44226,57271⟩,⟨79232,81152⟩,⟨76444,77312⟩,⟨60541,64138⟩,⟨45840,50308⟩,⟨79232,81152⟩,⟨79454,77312⟩]))) (by decide +kernel)

private theorem cover289 : rect ⟨81152,84992⟩ ⟨69632,77312⟩ :=
  tree_ok ⟨81152,84992⟩ ⟨69632,77312⟩ false (.cut (.cut (.leaf [⟨49043,60550⟩,⟨49913,66564⟩,⟨81152,83072⟩,⟨73491,73472⟩]) (.leaf [⟨47296,58545⟩,⟨50457,67428⟩,⟨83072,84992⟩,⟨74831,73472⟩])) (.cut (.leaf [⟨53866,64813⟩,⟨44314,57438⟩,⟨81152,83072⟩,⟨77730,77312⟩]) (.leaf [⟨52367,63106⟩,⟨44485,57716⟩,⟨83072,84992⟩,⟨79082,77312⟩]))) (by decide +kernel)

private theorem cover290 : rect ⟨77312,84992⟩ ⟨69632,77312⟩ :=
  cutX cover288 cover289

private theorem cover291 : rect ⟨77312,81152⟩ ⟨77312,84992⟩ :=
  tree_ok ⟨77312,81152⟩ ⟨77312,84992⟩ false (.cut (.cut (.leaf [⟨62248,68381⟩,⟨42971,49581⟩,⟨77312,79232⟩,⟨78738,79232⟩,⟨64752,67288⟩,⟨47562,46800⟩]) (.leaf [⟨59857,70503⟩,⟨39729,50312⟩,⟨79232,81152⟩,⟨79452,81152⟩,⟨63543,68909⟩,⟨42244,46116⟩,⟨79232,73395⟩])) (.leaf [⟨66522,68969⟩,⟨47726,44200⟩])) (by decide +kernel)

private theorem cover292 : rect ⟨81152,84992⟩ ⟨77312,84992⟩ :=
  tree_ok ⟨81152,84992⟩ ⟨77312,84992⟩ false (.cut (.cut (.leaf [⟨58590,69072⟩,⟨39614,50184⟩,⟨81152,83072⟩,⟨80654,81152⟩,⟨64378,66827⟩,⟨44949,43779⟩]) (.leaf [⟨57294,67606⟩,⟨39559,50132⟩,⟨83072,84992⟩,⟨81943,81152⟩])) (.cut (.leaf [⟨64238,69941⟩,⟨41015,43606⟩,⟨81152,63968⟩]) (.leaf [⟨62182,72147⟩,⟨35394,44006⟩,⟨83072,84992⟩,⟨83960,84992⟩,⟨67006,70494⟩,⟨43810,39472⟩]))) (by decide +kernel)

private theorem cover293 : rect ⟨77312,84992⟩ ⟨77312,84992⟩ :=
  cutX cover291 cover292

private theorem cover294 : rect ⟨77312,84992⟩ ⟨69632,84992⟩ :=
  cutY cover290 cover293

private theorem cover295 : rect ⟨69632,84992⟩ ⟨69632,84992⟩ :=
  cutX cover287 cover294

private theorem cover296 : rect ⟨69632,84992⟩ ⟨84992,100352⟩ :=
  tree_ok ⟨69632,84992⟩ ⟨84992,100352⟩ true (.leaf [⟨68810,77120⟩,⟨44529,45299⟩,⟨69632,44908⟩]) (by decide +kernel)

private theorem cover297 : rect ⟨69632,84992⟩ ⟨69632,100352⟩ :=
  cutY cover295 cover296

private theorem cover298 : rect ⟨84992,100352⟩ ⟨69632,84992⟩ :=
  tree_ok ⟨84992,100352⟩ ⟨69632,84992⟩ true (.cut (.cut (.cut (.leaf [⟨42734,64111⟩,⟨41895,72941⟩,⟨84992,88832⟩,⟨72940,77312⟩,⟨48347,61705⟩,⟨43529,61548⟩,⟨84992,88832⟩,⟨77634,77312⟩]) (.leaf [⟨39495,59865⟩,⟨43008,75511⟩,⟨88832,92672⟩,⟨76235,77312⟩,⟨50865,56471⟩,⟨45592,50278⟩,⟨88832,92672⟩,⟨84799,77312⟩])) (.cut (.cut (.leaf [⟨54612,66107⟩,⟨38707,51406⟩,⟨84992,88832⟩,⟨81143,81152⟩,⟨61260,63964⟩,⟨40478,43664⟩,⟨84992,78351⟩]) (.leaf [⟨59847,70850⟩,⟨34484,44690⟩,⟨84992,88832⟩,⟨83120,84992⟩,⟨63216,69758⟩,⟨37208,41307⟩,⟨84992,72134⟩])) (.leaf [⟨51007,70211⟩,⟨33356,52660⟩,⟨88832,92672⟩,⟨84137,84992⟩,⟨62542,66827⟩,⟨36849,39464⟩,⟨88832,66015⟩]))) (.leaf [⟨36992,71345⟩,⟨30314,77279⟩,⟨92672,100352⟩,⟨78642,84992⟩,⟨48013,66381⟩,⟨32581,52720⟩,⟨92672,100352⟩,⟨85426,84992⟩])) (by decide +kernel)

private theorem cover299 : rect ⟨84992,100352⟩ ⟨84992,100352⟩ :=
  tree_ok ⟨84992,100352⟩ ⟨84992,100352⟩ true (.cut (.cut (.cut (.leaf [⟨65065,75665⟩,⟨35456,39249⟩,⟨84992,55649⟩]) (.leaf [⟨61997,80408⟩,⟨29324,39410⟩,⟨88832,92672⟩,⟨87429,92672⟩,⟨66064,79197⟩,⟨33605,35953⟩,⟨88832,29557⟩])) (.leaf [⟨75123,78806⟩,⟨48577,31177⟩])) (.cut (.leaf [⟨57997,77970⟩,⟨25662,40383⟩,⟨92672,100352⟩,⟨87867,92672⟩,⟨62806,76788⟩,⟨30094,36071⟩,⟨92672,71657⟩]) (.leaf [⟨69933,89151⟩,⟨37312,30715⟩]))) (by decide +kernel)

private theorem cover300 : rect ⟨84992,100352⟩ ⟨69632,100352⟩ :=
  cutY cover298 cover299

private theorem cover301 : rect ⟨69632,100352⟩ ⟨69632,100352⟩ :=
  cutX cover297 cover300

private theorem cover302 : rect ⟨69632,100352⟩ ⟨100352,131072⟩ :=
  tree_ok ⟨69632,100352⟩ ⟨100352,131072⟩ true (.leaf [⟨83382,94480⟩,⟨55229,31661⟩]) (by decide +kernel)

private theorem cover303 : rect ⟨69632,100352⟩ ⟨69632,131072⟩ :=
  cutY cover301 cover302

private theorem cover304 : rect ⟨100352,131072⟩ ⟨69632,131072⟩ :=
  tree_ok ⟨100352,131072⟩ ⟨69632,131072⟩ false (.cut (.cut (.cut (.leaf [⟨36992,61916⟩,⟨30293,71364⟩,⟨100352,115712⟩,⟨88004,84992⟩]) (.leaf [⟨55112,87616⟩,⟨23173,39244⟩,⟨100352,115712⟩,⟨92928,100352⟩,⟨65884,85082⟩,⟨33116,30025⟩])) (.leaf [⟨10699,0⟩])) (.leaf [⟨76832,131072⟩,⟨45037,23842⟩])) (by decide +kernel)

private theorem cover305 : rect ⟨69632,131072⟩ ⟨69632,131072⟩ :=
  cutX cover303 cover304

private theorem cover306 : rect ⟨69632,131072⟩ ⟨8192,131072⟩ :=
  cutY cover276 cover305

private theorem cover307 : rect ⟨8192,131072⟩ ⟨8192,131072⟩ :=
  cutX cover199 cover306

private theorem closedCover : rect entire entire := cover307

private theorem coveredOrbit {t : Quad ℝ} (h : Orbit t)
    (hx : entire.Holds t.x) (hy : entire.Holds t.y) (hz : entire.Holds t.z)
    (hw : entire.Holds t.w) : fixed t := by
  by_cases mx : largest t
  · exact closedCover t h mx hx hy
  by_cases my : largest t.rot
  · exact fixed_unrot (closedCover t.rot h.rot my hy hz)
  by_cases mz : largest t.rot.rot
  · exact fixed_unrot (fixed_unrot (closedCover t.rot.rot h.rot.rot mz hz hw))
  have mw : largest t.rot.rot.rot := by
    simp only [largest,Quad.rot] at mx my mz ⊢
    grind
  exact fixed_unrot (fixed_unrot (fixed_unrot (closedCover t.rot.rot.rot h.rot.rot.rot mw hw hx)))

private theorem fourth_bounds {a b c d : ℝ} (ha : 0<a) (_hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ab : a^2 < 2*b) (bc : b^2 < 2*c) (cd : c^2 < 2*d) (da : d^2 < 2*a)
    (prod : a*b*c*d=1) : 1/8 ≤ a ∧ a ≤ 2 := by
  have step {u v : ℝ} (hu : 2≤u) (hv : u^2<2*v) : u<v := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤u by linarith)]
  have upper {u v s t : ℝ} (uv : u^2<2*v) (vs : v^2<2*s)
      (st : s^2<2*t) (tu : t^2<2*u) : u≤2 := by
    by_contra! h
    have a₁ := step h.le uv
    have a₂ := step (h.trans a₁).le vs
    have a₃ := step ((h.trans a₁).trans a₂).le st
    have a₄ := step (((h.trans a₁).trans a₂).trans a₃).le tu
    linarith
  have ub := upper bc cd da ab
  have uc := upper cd da ab bc
  have ud := upper da ab bc cd
  have less : a*b*c*d ≤ a*2*2*2 := by gcongr
  exact ⟨by linarith, upper ab bc cd da⟩

/-- With period four and product one, every entry of the recurrence is one. -/
theorem periodFour (r : ℕ → ℝ) (h₀ : 0<r 0) (h₁ : r 0^2/2<r 1)
    (rec : ∀ i, r (i+2) = r (i+1)^2/2+(r (i+1)-r i^2/2)/r (i+1)^3)
    (period : ∀ i, r (i+4) = r i) (prod : r 0*r 1*r 2*r 3=1) : ∀ i, r i=1 := by
  have dom (n : ℕ) : 0<r n ∧ r n^2/2 < r (n+1) := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      have hp : 0<r (n+1) := lt_of_le_of_lt (by positivity) ih.2
      refine ⟨hp,?_⟩
      change r (n+1)^2/2 < r (n+2)
      rw [rec n]
      exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr ih.2) (pow_pos hp _))
  let t : Quad ℝ := ⟨r 0,r 1,r 2,r 3⟩
  have s (n : ℕ) : Step (r n) (r (n+1)) (r (n+2)) := ⟨by linarith [(dom n).2],rec n⟩
  have s₀ : Step t.x t.y t.z := s 0
  have s₁ : Step t.y t.z t.w := s 1
  have p₀ : r 4=r 0 := period 0
  have p₁ : r 5=r 1 := period 1
  have s₂ : Step t.z t.w t.x := by simpa [t,Nat.reduceAdd,p₀] using s 2
  have s₃ : Step t.w t.x t.y := by simpa [t,Nat.reduceAdd,p₀,p₁] using s 3
  have hpos : 0<t.x ∧ 0<t.y ∧ 0<t.z ∧ 0<t.w :=
    ⟨(dom 0).1,(dom 1).1,(dom 2).1,(dom 3).1⟩
  obtain ⟨hx,hy,hz,hw⟩ := hpos
  have pp : t.x*t.y*t.z*t.w=1 := prod
  have px := fourth_bounds hx hy hz hw s₀.1 s₁.1 s₂.1 s₃.1 pp
  have py := fourth_bounds hy hz hw hx s₁.1 s₂.1 s₃.1 s₀.1 (by convert pp using 1; ring)
  have pz := fourth_bounds hz hw hx hy s₂.1 s₃.1 s₀.1 s₁.1 (by convert pp using 1; ring)
  have pw := fourth_bounds hw hx hy hz s₃.1 s₀.1 s₁.1 s₂.1 (by convert pp using 1; ring)
  have orbit : Orbit t := ⟨px.1,py.1,pz.1,pw.1,s₀,s₁,s₂,s₃,pp⟩
  have allFour := coveredOrbit orbit (full_ok px.1 px.2) (full_ok py.1 py.2)
    (full_ok pz.1 pz.2) (full_ok pw.1 pw.2)
  have start : r 0=1 ∧ r 1=1 := ⟨allFour.1,allFour.2.1⟩
  have all (n : ℕ) : r n=1 ∧ r (n+1)=1 := by
    induction n with
    | zero => exact start
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      change r (n+2)=1
      rw [rec n,ih.1,ih.2]; norm_num
  exact fun i => (all i).1

end OMA.FourPeriod


/-!
A periodic orbit is obtained at a positive maximizer of a scale-invariant
cyclic quotient on eight positive coordinates. The auxiliary variables below
give a compact feasible set without dividing by vanishing coordinates.
-/

namespace OMA.PeriodicRatio

open Set Filter Topology Finset
open scoped BigOperators

private abbrev I := Fin 8
private abbrev V := I → ℝ
private def w (x : V) := ∑ i, x i ^ 4
private noncomputable def denom (x : V) := ∑ i, x i ^ 2 / x (i+1)
private noncomputable def score (x : V) := w x / denom x ^ 4
private def good (x : V) := ∀ i, 0 < x i
private def feasible : Set (V × V) := {p | p ∈ Set.Icc (0:V×V) 1 ∧
    (∑ i, p.2 i) ≤ 1 ∧ ∀ i, p.1 i ^ 2 ≤ p.2 i * p.1 (i+1)}

private lemma compact_feasible : IsCompact feasible := by
  apply (isCompact_Icc (a:=(0:V×V)) (b:=1)).of_isClosed_subset _ (fun _ hp => hp.1)
  have hsum : IsClosed {p : V × V | (∑ i, p.2 i) ≤ 1} :=
    isClosed_le (f:=fun p : V × V => ∑ i, p.2 i) (g:=fun _ => (1:ℝ)) (by fun_prop) continuous_const
  have hcon (i : I) : IsClosed {p : V × V | p.1 i ^ 2 ≤ p.2 i * p.1 (i+1)} :=
    isClosed_le (f:=fun p : V × V => p.1 i ^ 2) (g:=fun p => p.2 i * p.1 (i+1)) (by fun_prop) (by fun_prop)
  apply isClosed_Icc.inter (hsum.inter ?_)
  have he : (fun p : V × V => ∀ i : I, p.1 i ^ 2 ≤ p.2 i * p.1 (i+1)) =
      ⋂ i : I, {p : V × V | p.1 i ^ 2 ≤ p.2 i * p.1 (i+1)} := by
    funext p
    apply propext
    change (∀ i : I, p ∈ ({q : V × V | q.1 i ^ 2 ≤ q.2 i * q.1 (i+1)} : Set _)) ↔
      p ∈ ⋂ i : I, {q : V × V | q.1 i ^ 2 ≤ q.2 i * q.1 (i+1)}
    exact Set.mem_iInter.symm
  rw [he]
  exact isClosed_iInter hcon

private lemma denom_pos {x : V} (hx : good x) : 0 < denom x :=
  Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hx i)) (hx _)) univ_nonempty

private lemma w_pos {x : V} (hx : good x) : 0 < w x :=
  Finset.sum_pos (fun i _ => pow_pos (hx i) _) univ_nonempty

private lemma attainable {x : V} (hx : good x) :
    ∃ p ∈ feasible, w p.1 = score x := by
  let D := denom x
  have hD : 0 < D := denom_pos hx
  let y : V := fun i => x i / D
  let b : V := fun i => (x i ^ 2 / x (i+1)) / D
  have hb (i : I) : 0 ≤ b i := (div_pos (div_pos (sq_pos_of_pos (hx _)) (hx _)) hD).le
  have sb : ∑ i, b i = 1 := by
    unfold b; rw [← Finset.sum_div]; exact div_self hD.ne'
  have b1 (i : I) : b i ≤ 1 := sb ▸ (single_le_sum (fun j _ => hb j) (mem_univ i))
  have yrel (i : I) : y i ^ 2 = b i * y (i+1) := by
    dsimp [y,b]; field_simp [hD.ne',(hx (i+1)).ne']
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image y univ_nonempty
  have ym : y j ≤ 1 := by
    have h := yrel j
    have hs := (hmax _ (mem_univ (j+1)))
    have hn : 0 < y j := div_pos (hx _) hD
    have hn' : 0 < y (j+1) := div_pos (hx _) hD
    nlinarith [mul_le_mul_of_nonneg_right (b1 j) hn'.le]
  refine ⟨(y,b),⟨⟨⟨fun i => (div_pos (hx i) hD).le,hb⟩,
    ⟨fun i => (hmax _ (mem_univ i)).trans ym,b1⟩⟩,sb.le,fun i => (yrel i).le⟩,?_⟩
  simp only [w,score,y,div_pow,Finset.sum_div,D]

private def trial : V := fun i => if i.val < 4 then 1 else 2

private lemma trial_good : good trial := by intro i; dsimp [trial]; split <;> norm_num

private lemma trial_value : 1/512 < score trial := by
  norm_num [score,w,denom,Fin.sum_univ_succ,trial,Fin.val_add,Fin.val_succ]

private def idx (n : ℕ) : I := Fin.ofNat 8 n

private lemma idx_succ (n : ℕ) : idx (n+1) = idx n+1 := by
  apply Fin.ext
  simp [idx,Fin.val_add,Nat.add_mod]

private lemma all_cycle (P : I → Prop) (step : ∀ i, P i → P (i+1)) (hit : ∃ i, P i) :
    ∀ i, P i := by
  obtain ⟨j,hj⟩ := hit
  have h (n : ℕ) : P (j + idx n) := by
    induction n with
    | zero => simpa [idx] using hj
    | succ n ih => simpa [idx_succ,add_assoc] using step _ ih
  intro i
  have e : idx (i-j).val = i-j := Fin.ext (Nat.mod_eq_of_lt (i-j).isLt)
  simpa [e] using h (i-j).val

private lemma optimizer : ∃ x : V, good x ∧ 1/512 < score x ∧
    ∀ y, good y → score y ≤ score x := by
  obtain ⟨test,ht,vt⟩ := attainable trial_good
  have cont : Continuous (fun p : V × V => w p.1) := by unfold w; fun_prop
  obtain ⟨p,hp,hm⟩ := compact_feasible.exists_isMaxOn ⟨test,ht⟩ cont.continuousOn
  have value : 1/512 < w p.1 := by
    have ma : w test.1 ≤ w p.1 := hm ht
    rw [vt] at ma
    exact trial_value.trans_le ma
  have nonzero : ∃ i, 0 < p.1 i := by
    by_contra! h
    have z (i : I) : p.1 i = 0 := le_antisymm (h i) (hp.1.1.1 i)
    simp [w,z] at value
    linarith
  have positive : good p.1 := by
    apply all_cycle _ _ nonzero
    intro i hi
    by_contra! h
    have hz : p.1 (i+1) = 0 := le_antisymm h (hp.1.1.1 _)
    have hb := hp.2.2 i
    rw [hz,mul_zero] at hb
    exact (sq_pos_of_pos hi).not_ge hb
  have dpos := denom_pos positive
  have bound : denom p.1 ≤ 1 := le_trans (Finset.sum_le_sum fun i _ =>
    (div_le_iff₀ (positive (i+1))).mpr (hp.2.2 i)) hp.2.1
  have improve : w p.1 ≤ score p.1 := by
    apply (le_div_iff₀ (pow_pos dpos 4)).mpr
    exact mul_le_of_le_one_right (w_pos positive).le (pow_le_one₀ dpos.le bound)
  refine ⟨p.1,positive,value.trans_le improve,fun y hy => ?_⟩
  obtain ⟨q,hq,hval⟩ := attainable hy
  rw [← hval]
  exact le_trans (hm hq) improve

private def perturb (x : V) (j : I) (t : ℝ) : V :=
  fun i => x i + (if i = j then 1 else 0) * t

private lemma perturb_zero (x : V) (j : I) : perturb x j 0 = x := by ext i; simp [perturb]

private lemma slot (x : V) (j i : I) : HasDerivAt (fun t => perturb x j t i)
    (if i=j then 1 else 0) 0 := by
  apply (((hasDerivAt_id (0:ℝ)).const_mul (if i=j then (1:ℝ) else 0)).const_add (x i)).congr_deriv
  simp

private lemma station {x : V} (hx : good x) (hm : ∀ y, good y → score y ≤ score x) (j : I) :
    2*(x j/x (j+1)) - (x (j-1)/x j)^2 = (denom x/w x) * x j^3 := by
  have dW : HasDerivAt (fun t => w (perturb x j t)) (4*x j^3) 0 := by
    apply (HasDerivAt.fun_sum (u:=univ) fun i _ => (slot x j i).pow 4).congr_deriv
    simp [perturb_zero,mul_ite]
  have dD : HasDerivAt (fun t => denom (perturb x j t))
      (2*(x j/x (j+1))-(x (j-1)/x j)^2) 0 := by
    apply (HasDerivAt.fun_sum (u:=univ) fun i _ =>
      ((slot x j i).pow 2).div (slot x j (i+1)) (by simpa [perturb_zero] using (hx (i+1)).ne')).congr_deriv
    have t1 (i : I) :
        (2*x i*(if i=j then 1 else 0)*x (i+1))/(x (i+1))^2 =
        (if i=j then 2*(x j/x (j+1)) else 0) := by
      by_cases h : i = j
      · subst i
        simp
        field_simp [(hx (j+1)).ne']
      · simp [h]
    have t2 (i : I) : ((x i)^2*(if i+1=j then 1 else 0))/(x (i+1))^2 =
        (if i=j-1 then (x (j-1)/x j)^2 else 0) := by
      by_cases h : i = j-1
      · have hi := eq_sub_iff_add_eq.mp h
        rw [if_pos h,if_pos hi,hi,h,mul_one,div_pow]
      · rw [if_neg h,if_neg (fun h' => h (eq_sub_iff_add_eq.mpr h'))]
        simp
    simp only [perturb_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,sub_div]
    simp only [Pi.pow_apply,perturb_zero,t1,t2,Finset.sum_sub_distrib]
    simp
  have dpos := denom_pos hx
  have localMaximum : IsLocalMax (fun t => score (perturb x j t)) 0 := by
    have hp (i : I) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < perturb x j t i :=
      (slot x j i).continuousAt.eventually_const_lt (by simpa [perturb_zero] using hx i)
    filter_upwards [eventually_all.mpr hp] with t ht
    simpa [perturb_zero] using hm _ ht
  have dd := localMaximum.hasDerivAt_eq_zero (dW.div (dD.pow 4)
    (by simpa [perturb_zero] using (pow_pos dpos 4).ne'))
  simp only [perturb_zero,Nat.cast_ofNat,Nat.reduceSub] at dd
  have hw := w_pos hx
  generalize he : 2*(x j/x (j+1)) - (x (j-1)/x j)^2 = c at dd ⊢
  have hn := (div_eq_zero_iff.mp dd).resolve_right (pow_ne_zero _ (pow_ne_zero _ dpos.ne'))
  have hc : denom x ^ 3 * (x j^3 * denom x - w x*c) = 0 := by linear_combination hn / 4
  have h := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ dpos.ne')
  field_simp [hw.ne']
  linarith only [h]


private noncomputable def ratio (x : V) (j : I) := x j / x (j+1)

private lemma idx_period (n : ℕ) : idx (n+8) = idx n := by
  apply Fin.ext
  simp [idx]

private lemma dynamics {x : V} (hx : good x) (hm : ∀ y, good y → score y ≤ score x) :
    ∀ j : I, ratio x (j+1+1) = ratio x (j+1)^2/2 +
      (ratio x (j+1)-ratio x j^2/2)/ratio x (j+1)^3 := by
  let L := denom x/w x
  have stat (i : I) : 2*ratio x (i+1)-ratio x i^2 = L*x (i+1)^3 := by
    simpa [ratio,L] using station hx hm (i+1)
  intro j
  have e₁ := stat j
  have e₂ := stat (j+1)
  have hp : 0 < ratio x (j+1) := div_pos (hx _) (hx _)
  have hprod : (ratio x (j+1)) ^ 3 * x (j+1+1)^3 = x (j+1)^3 := by
    rw [← mul_pow]
    dsimp [ratio]
    rw [div_mul_cancel₀ _ (hx _).ne']
  rw [← sub_eq_iff_eq_add',eq_div_iff (pow_ne_zero 3 hp.ne')]
  linear_combination (ratio x (j+1))^3 / 2 * e₂ - e₁/2 + L/2 * hprod

end OMA.PeriodicRatio

open OMA.PeriodicRatio OMA.S_mo_217995 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217995.main) := by
  intro hall
  obtain ⟨x,hx,hv,hm⟩ := optimizer
  let r := fun n : ℕ => ratio x (idx n)
  have hp : 0 < r 0 := div_pos (hx _) (hx _)
  have hs := station hx hm (idx 0+1)
  have he : 2*r 1-r 0^2 = (denom x/w x)*x (idx 0+1)^3 := by
    simpa only [r,idx_succ,ratio,add_sub_cancel_right] using hs
  have hsecond : r 0 ^ 2 / 2 < r 1 := by
    linarith [mul_pos (div_pos (denom_pos hx) (w_pos hx)) (pow_pos (hx (idx 0+1)) 3)]
  have hrec (n : ℕ) : r (n+2) = r (n+1)^2/2 + (r (n+1)-r n^2/2)/r (n+1)^3 := by
    simpa only [r,show n+2=n+1+1 by omega,idx_succ] using dynamics hx hm (idx n)
  have one := hall r hp hsecond hrec ⟨8,by decide,fun n => by simp [r,idx_period]⟩
  have equal (i : I) : x (i+1) = x i := by
    have e : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have h := one i.val
    change x (idx i.val) / x (idx i.val+1) = 1 at h
    rw [e,div_eq_iff (hx _).ne',one_mul] at h
    exact h.symm
  have const := all_cycle (fun i => x i = x 0) (fun i h => (equal i).trans h) ⟨0,rfl⟩
  have hh : score x = 1/512 := by
    simp only [score,w,denom,const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [(hx 0).ne']
    ring
  linarith


import Flex

/-! # Normalize an ordered pair at the prescribed threshold

The frame is defined by its rows and proved orthogonal by a determinant
identity. Both choices of the sign of the second coordinate are allowed.
-/

noncomputable section
namespace Tammes23.Example
set_option maxHeartbeats 2500000

def north : V := (0,0,1)
def readAxes (e f a x : V) : V := (inner3 e x,inner3 f x,inner3 a x)
def axes (e f a : V) : Frame := fun i => readAxes e f a (standard i)
def rightAxis (a b : V) : V := Mesh.sigma⁻¹ • (b - cap • a)

theorem basis_read (e f a x : V) : act (axes e f a) x = readAxes e f a x := by
  ext <;> simp only [act,axes,show standard 0 = (1,0,0) by rfl,
    show standard 1 = (0,1,0) by rfl,show standard 2 = (0,0,1) by rfl,
    readAxes,inner3,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring

theorem det_product (a b x y : V) :
    inner3 (turn a b) x * inner3 (turn a b) y =
    (sq3 a*sq3 b-inner3 a b^2)*inner3 x y -
      sq3 b*inner3 a x*inner3 a y - sq3 a*inner3 b x*inner3 b y +
      inner3 a b*(inner3 a x*inner3 b y + inner3 a y*inner3 b x) := by
  simp only [turn,inner3,sq3]
  ring

theorem axes_frame {a e : V} (ha : sq3 a = 1) (he : sq3 e = 1) (perp : inner3 a e = 0)
    {s : ℝ} (hs : s^2=1) : axes e (s • turn a e) a ∈ frames := by
  intro i j
  have h := det_product a e (standard i) (standard j)
  rw [ha,he,perp] at h
  have identity (x y : V) :
      inner3 (readAxes e (s • turn a e) a x) (readAxes e (s • turn a e) a y) =
      inner3 e x*inner3 e y + s^2*(inner3 (turn a e) x * inner3 (turn a e) y) +
      inner3 a x*inner3 a y := by
    unfold readAxes
    rw [dot_mulL,dot_mulL]
    change inner3 e x*inner3 e y + s*inner3 (turn a e) x*(s*inner3 (turn a e) y) +
      inner3 a x*inner3 a y = _
    ring
  unfold axes
  rw [identity,hs,h,← standard_mem i j]
  ring

theorem sigma_cap : Mesh.sigma^2 = 1-cap^2 := by
  rw [Mesh.sigma_sq];norm_num [Mesh.cPlus,cap]

theorem right_properties {a b : V} (ha : sq3 a = 1) (hb : sq3 b = 1)
    (hab : inner3 a b = cap) :
    sq3 (rightAxis a b) = 1 ∧ inner3 a (rightAxis a b) = 0 ∧
    inner3 (rightAxis a b) b = Mesh.sigma ∧ inner3 (turn a (rightAxis a b)) b = 0 := by
  have hp := Mesh.sigma_pos.ne'
  have hh := sigma_cap
  unfold sq3 at ha hb ⊢
  unfold rightAxis
  simp only [dot_mulL,dot_mulR,dot_subL,dot_subR,ha,hb,hab,swap_pair b a]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp;linarith
  · ring
  · field_simp;linarith
  · rw [turn_mul,dot_mulL]
    simp only [inner3,turn,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

def forAnchor (a b : V) (s : ℝ) := axes (rightAxis a b) (s • turn a (rightAxis a b)) a

theorem anchor_images {a b : V} (ha : sq3 a = 1) (hb : sq3 b = 1)
    (hab : inner3 a b = cap) {s : ℝ} (hs : s^2=1) :
    forAnchor a b s ∈ frames ∧ act (forAnchor a b s) a = north ∧
    act (forAnchor a b s) b = east := by
  obtain ⟨unit,perp,pos,ort⟩ := right_properties ha hb hab
  unfold forAnchor
  refine ⟨axes_frame ha unit perp hs,?_,?_⟩
  · rw [basis_read,readAxes,swap_pair _ a,perp,dot_mulL,skew_zero,mul_zero,show inner3 a a = 1 from ha]
    rfl
  · rw [basis_read,readAxes,pos,dot_mulL,ort,mul_zero,hab]
    norm_num [east,Mesh.cPlus,cap]

theorem circle_xy {x : V} (h : inner3 north x = cap) (hu : sq3 x = 1) :
    ∃ a b : ℝ, x = (Mesh.sigma*a,Mesh.sigma*b,Mesh.cPlus) ∧ a^2+b^2=1 := by
  have hz : x.2.2 = cap := by simpa [north,inner3] using h
  have hs := Mesh.sigma_pos.ne'
  refine ⟨x.1/Mesh.sigma,x.2.1/Mesh.sigma,?_,?_⟩
  · rw [mul_div_cancel₀ _ hs,mul_div_cancel₀ _ hs,show Mesh.cPlus = cap by norm_num [Mesh.cPlus,cap]]
    exact Prod.ext rfl (Prod.ext rfl hz)
  · unfold sq3 inner3 at hu
    rw [hz] at hu
    field_simp
    linarith [sigma_cap]

theorem flip_image (a b x : V) (s : ℝ) :
    act (forAnchor a b s) x =
      ((act (forAnchor a b 1) x).1,s*(act (forAnchor a b 1) x).2.1,(act (forAnchor a b 1) x).2.2) := by
  simp only [forAnchor,basis_read,readAxes,dot_mulL,one_mul]

end Tammes23.Example

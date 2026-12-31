import Count

/-! # An unconditional isolation collar for the constructed components

Here the threshold is enlarged by 3.5e-9 *above the exact value*,
well beyond the threshold used in the search. We use a rational test
distance rather than the exact maximizer of the barrier function.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Packing Label Realization first22 GrowthFor error orbit_growth error_cont
  chosen dist_nonneg dist_zero Order23 Frame frames isometry configs)
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

def delta : ℝ := 64/10^6
def allowed : ℝ := 35/10^10

theorem delta_range : 0<delta ∧ delta<reach ∧ allowed < barrier delta := by
  norm_num [delta,allowed,reach,barrier]

theorem barrier_lower {d : ℝ} (hd : 0≤d) (hu : d≤delta) :
    d/18000 ≤ barrier d := by
  have b := mul_nonneg hd (sub_nonneg.mpr hu)
  unfold delta at b
  unfold barrier
  linarith only [b,hd]

variable {z y w : Packing} {c m : ℝ} {π : Order23} {S : Set Packing}

theorem collar (real : Realization c z) (g : GrowthFor (first22 z) c)
    (hs : IsPreconnected S) (sub : S ⊆ configs (c+allowed))
    (hy : y ∈ S) (start : error (first22 z) π y=0) (hw : w ∈ S) :
    error (first22 z) π w < delta ∧
    ∀ t : ℝ, w ∈ configs t → c ≤ t ∧ error (first22 z) π w ≤ 18000*(t-c) ∧
      (t≤c → ∃ R ∈ frames, first22 z = Example.orient R (chosen π w)) := by
  have hc : c≤723/1000 := by linarith only [real.2.1]
  have grow (a : Packing) {t} (ha : a ∈ configs t) (le : error (first22 z) π a ≤ delta) :
      barrier (error (first22 z) π a) ≤ t-c :=
    (growth_lower (dist_nonneg _ _) (le.trans delta_range.2.1.le) le_rfl hc).trans
      (orbit_growth g ha π)
  have tiny : error (first22 z) π w < delta := by
    by_contra! h
    obtain ⟨a,ha,e⟩ := hs.intermediate_value₂ hy hw (error_cont _ π).continuousOn
      (continuousOn_const (c:=delta)) (start.trans_le delta_range.1.le) h
    have hh := grow a (sub ha) e.le
    rw [e] at hh
    linarith only [hh,delta_range.2.2]
  refine ⟨tiny,?_⟩
  intro t ht
  have h0 : 0 ≤ error (first22 z) π w := dist_nonneg _ _
  have lin := (barrier_lower h0 tiny.le).trans (grow _ ht tiny.le)
  refine ⟨by linarith,by linarith,?_⟩
  intro he
  exact dist_zero (by linarith : error (first22 z) π w=0)

def widen (a : Band) : Band := ⟨a.mid,a.err+64*10^44⟩
def expanded (u : Cube) := (widen u.1,widen u.2.1,widen u.2.2)

theorem Sat.wider {a : Band} {x y : ℝ} (h : Sat a x) (hxy : (x-y)^2≤delta^2) :
    Sat (widen a) y := by
  have small : |x-y|≤delta := abs_le_of_sq_le_sq hxy delta_range.1.le
  unfold Sat at h ⊢
  rw [abs_le] at small h ⊢
  norm_num [widen,den,delta] at small h ⊢
  constructor <;> linarith only [h,small]

theorem wide_sites {X Y : Site → V} (hx : Located X) (h : Example.Radius X Y < delta)
    (i : Site) : Enclosed (expanded (base i)) (Y i) := by
  have d : chord (X i) (Y i) ≤ ∑ j, chord (X j) (Y j) :=
    single_le_sum (f:=fun j => chord (X j) (Y j)) (fun _ _ => chord_nonneg _ _) (mem_univ i)
  rw [Example.radius_sq] at d
  have hn : 0 ≤ Example.Radius X Y := Real.sqrt_nonneg _
  have b := d.trans (sq_le_sq₀ hn delta_range.1.le |>.mpr h.le)
  obtain ⟨a,b',c⟩ := located_sites hx i
  unfold chord at b
  have A := sq_nonneg ((X i).1-(Y i).1)
  have B := sq_nonneg ((X i).2.1-(Y i).2.1)
  have C := sq_nonneg ((X i).2.2-(Y i).2.2)
  exact ⟨a.wider (by linarith only [B,C,b]),b'.wider (by linarith only [A,C,b]),
    c.wider (by linarith only [A,B,b])⟩

theorem wide_orientation {X Y : Site → V} (hx : Located X) (h : Example.Radius X Y < delta) :
    0 < detX Y := by
  have enc := wide_sites hx h
  exact ((enc 5).dot ((enc 16).cross (enc 9))).pos (by decide +kernel)

theorem det_preserved {R : Frame} (hr : R ∈ frames) (Y : Site → V) :
    detX (Example.orient R Y)^2 = detX Y^2 := by
  simp only [detX,vol,← Example.triple,Example.gram_three,Example.orient,sq3,isometry hr]

theorem not_flat {X : Site → V} (hx : Located X) (h : error X π y < delta) :
    detX (chosen π y) ≠ 0 := by
  obtain ⟨R,hr,he,_⟩ := Example.attained X (chosen π y)
  unfold error at h
  rw [he] at h
  have pos := wide_orientation hx (Y:=Example.orient R (chosen π y)) h
  have hp := sq_pos_of_pos pos
  rw [det_preserved hr] at hp
  exact fun e => by rw [e] at hp;norm_num at hp

theorem det_cont (π : Order23) : Continuous (fun y => detX (chosen π y)) := by
  have h (i : Site) : Continuous (fun y => chosen π y i) :=
    continuous_apply (π (Tree.embed i))
  exact Example.dot_cont (h 5) (Example.turn_cont (h 16) (h 9))

end Tammes23.Chamber

import Order.WallSubset

noncomputable section
open LJ hiding box
open Real Finset
open scoped Classical
namespace Orient.Vib.Block.Frame
open Concrete FinVol

variable {D : Finset Lattice} {M N top : ℕ} {R r K : ℝ} {ζ : Lattice → ℝ}
    (p : Frame D M) (q : Frame D N)

lemma wall_read (hs : 4*r ≤ R) (a : Params)
    {X : Field M} {Y : Field N} (e : ∀ v ∈ D, X (p.atSite v) = Y (q.atSite v))
    {j : Lattice × WallCode top} (hj : j ∈ wallSet D R r top) :
    Mod.argument a (p.placeWall j) X = Mod.argument a (q.placeWall j) Y := by
  obtain ⟨m,t⟩ := mem_product.mp hj
  have small : 4*(2:ℝ)^j.2.1.val ≤ R :=
    (mul_le_mul_of_nonneg_left (mem_filter.mp t).2.le (by norm_num : (0:ℝ) ≤ 4)).trans hs
  have h (v) (hv : v ∈ box (4*2^j.2.1.val)) :
      periodic X (p.atSite j.1) v = periodic Y (q.atSite j.1) v :=
    p.patches e m v ((box_distance hv).trans small)
  unfold Mod.argument Mod.wallMap
  rw [smul_apply,smul_apply]
  exact congrArg (fun y => _ • Mod.four y) (Mod.tests_congr (List.get_mem _ j.2.2) h)

lemma basis_on (j : Index D) (v : Lattice) (m : v ∈ D) :
    p.basis j (p.atSite v) = if v = (slot D j).1 then unitPlane (slot D j).2 else 0 := by
  have a : p.atSite v = p.site j ↔ v = (slot D j).1 :=
    ⟨fun h => p.inj m (slot_mem _ _) h,fun h => by rw [h]; rfl⟩
  simp only [basis,Mod.atom,a]

lemma wall_basis (hs : 4*r ≤ R) (a : Params)
    {j : Lattice × WallCode top} (hj : j ∈ wallSet D R r top) (i : Index D) :
    Mod.argument a (p.placeWall j) (p.basis i) =
      Mod.argument a (q.placeWall j) (q.basis i) :=
  p.wall_read q hs a (fun v m => (p.basis_on i v m).trans (q.basis_on i v m).symm) hj

lemma wall_incident (a : Params) (j : Lattice × WallCode top) (i : Index D)
    (ne : Mod.argument a (p.placeWall j) (p.basis i) ≠ 0) :
    p.placeWall j ∈ Mod.incident (p.site i) top := by
  by_contra out
  apply ne
  rw [← map_zero (Mod.argument a (p.placeWall j))]
  exact Mod.argument_congr _ _ fun v hv => by
    have e : v ≠ p.site i := by rintro rfl; contradiction
    simp [basis,Mod.atom,e]

lemma wall_oscillation (hs : 4*r ≤ R) (safe : Protected D R ζ)
    (hk : 0 < K) (lip : ∀ v w, |ζ v-ζ w| ≤ K*distance v w)
    (j : Lattice × WallCode top) (hj : j ∈ wallSet D R r top) :
    Mod.Oscillation (64*K^2) (cutoff D ζ) p.site (p.placeWall j) := by
  have g := (pull_spec p.pos p.base p.fit ζ hk.le safe lip).2.2
  have s := (mem_filter.mp (mem_product.mp hj).2).2
  let t := (2:ℝ)^j.2.1.val
  have size : 4*t ≤ R := (mul_le_mul_of_nonneg_left s.le (by norm_num : (0:ℝ) ≤ 4)).trans hs
  have step (i) (m : p.placeWall j ∈ Mod.incident (p.site i) top) :
      |cutoff D ζ i - p.lift ζ (p.atSite j.1)| ≤ K*(4*t) := by
    obtain ⟨v,mv,e⟩ := mem_image.mp ((Mod.in_footprint _ _).mpr m)
    have near : distance 0 v ≤ 4*t := box_distance mv
    have b := g (p.atSite j.1) v (near.trans (by linarith [show 0 < t by unfold t; positivity]))
    change translation p.pos v (p.atSite j.1) = p.atSite (slot D i).1 at e
    rw [e] at b
    change |p.lift ζ (p.atSite (slot D i).1) - p.lift ζ (p.atSite j.1)| ≤ _ at b
    rw [p.read ζ _ (slot_mem D i)] at b
    exact b.trans (mul_le_mul_of_nonneg_left near hk.le)
  intro i v hi hv
  have h := abs_sub_le (cutoff D ζ i) (p.lift ζ (p.atSite j.1)) (cutoff D ζ v)
  rw [abs_sub_comm (p.lift ζ (p.atSite j.1)) (cutoff D ζ v)] at h
  have b : |cutoff D ζ i-cutoff D ζ v| ≤ 8*K*t := by linarith only [h,step i hi,step v hv]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) b 2).trans_eq (by
    change (8*K*t)^2 = 64*K^2*t^2
    ring)

end Orient.Vib.Block.Frame

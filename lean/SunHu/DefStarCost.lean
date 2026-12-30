import SunHu.SharpEnergy

/-! Strain and failure cost in an arbitrary finite configuration.
The hexagon test in the companion estimate is at tolerance 1/50.
The strict quadratic contact of the pair minorant pays for every
smaller tolerance and for all twelve local squared errors. -/
open LJ LJ.Low Finset MeasureTheory Real
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex

variable {p : Powers} (A : Thermal.Pairs p) {Y : Finset Plane} {x : Plane}
  {r q e θ : ℝ}

def strength := A.ground.quad.choose
theorem strength_pos : 0 < strength A := A.ground.quad.choose_spec.1

def pairs (p : Powers) (Y : Finset Plane) (x : Plane) :=
  Y.offDiag.filter (fun z => dist z.1 x ≤ 2*p.a ∧ dist z.2 x ≤ 2*p.a)

def price (u : Plane × Plane) := A.ground.w (u.1-u.2)
def work (Y : Finset Plane) (x : Plane) := ∑ z ∈ pairs p Y x, price A z

theorem price_nn (z) (h : z ∈ Y.offDiag) : 0 ≤ price A z :=
  A.ground.w_nonneg (sub_ne_zero.mpr (mem_offDiag.mp h).2.2)

theorem work_nn (Y : Finset Plane) (x : Plane) : 0 ≤ work A Y x :=
  sum_nonneg (fun z h => price_nn A z (mem_filter.mp h).1)

theorem short {y x : Plane} (p : Powers)
    (h : |‖y-x‖^2-p.a^2| ≤ 1/50*p.a^2) :
    dist y x ≤ 2*p.a := by
  have t := p.a_pos
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  linarith [(abs_le.mp h).2,sq_nonneg p.a]

theorem contact {u v : Plane} (a : u ∈ Y) (b : v ∈ Y) (du : dist u x ≤ 2*p.a)
    (dv : dist v x ≤ 2*p.a) (h : |‖u-v‖^2-p.a^2| ≤ 1/50*p.a^2) :
    |‖u-v‖^2-p.a^2| ≤ √(work A Y x/strength A)*p.a^2 := by
  have t := p.a_pos
  have k := strength_pos A
  have d := work_nn A Y x
  have z : |‖u-v‖^2/p.a^2-1| ≤ 1/50 := by
    rw [div_sub_one (by positivity),abs_div,abs_of_pos (sq_pos_of_pos t),
      div_le_iff₀ (by positivity)]
    exact h
  have ne : u ≠ v := by intro m;norm_num [m] at z
  have hp : (u,v) ∈ pairs p Y x := mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,ne⟩,du,dv⟩
  have r : strength A*(‖u-v‖^2/p.a^2-1)^2 ≤ work A Y x :=
    (show strength A*(‖u-v‖^2/p.a^2-1)^2 ≤ price A (u,v) from
      A.ground.quad.choose_spec.2 _ z).trans
        (single_le_sum (fun z hz => price_nn A z (mem_filter.mp hz).1) hp)
  have g : |‖u-v‖^2/p.a^2-1| ≤ √(work A Y x/strength A) := by
    apply (le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs,le_div_iff₀ k,mul_comm]
    exact r
  rwa [div_sub_one (by positivity),abs_div,abs_of_pos (sq_pos_of_pos t),
    div_le_iff₀ (by positivity)] at g

theorem refine_hex (v : x ∈ Y) (h : HexS p.a (1/50) Y x) :
    HexS p.a (√(work A Y x/strength A)) Y x := by
  obtain ⟨f,s,k,g,b,c⟩ := h
  have n (i) := short p (g i)
  exact ⟨f,s,k,fun i => contact A (s i).1 v (n i)
    (by rw [dist_self];have := p.a_pos;positivity) (g i),
    fun i => contact A (s (i+1)).1 (s i).1 (n _) (n _) (b i),c⟩

def delta (p : Powers) (Y : Finset Plane) := EF p.m p.n Y - Y.card*p.e

theorem total_price (Y : Finset Plane) : (∑ z ∈ Y.offDiag,price A z) ≤ 2*delta p Y := by
  obtain ⟨G,le,_,zero,rapid,_⟩ := A.ground.exists_G one_pos
  obtain ⟨f,_,_,_,cost⟩ := (A.cfg Y).k1 G rapid le zero
  have v := cost Y.offDiag (fun _ h => mem_offDiag.mp h)
  change (∑ z ∈ Y.offDiag,price A z) + (∫ x, f x^2) ≤ 2*delta p Y at v
  exact (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans v


def overlap (r : ℝ) := ((4+r)/r)^2

theorem total_work {T : Finset Plane} (sub : T ⊆ Y) (sep : Nets.Sparse Y (p.a*r))
    (rp : 0 < r) : (∑ x ∈ T, work A Y x) ≤ 2*overlap r*delta p Y := by
  have a := p.a_pos
  have h (z : Plane × Plane) (_ : z ∈ Y.offDiag) :
      ((T.filter (fun x => z ∈ pairs p Y x)).card:ℝ) ≤ overlap r := by
    let S := T.filter (fun x => z ∈ pairs p Y x)
    have hs : S ⊆ Y := (filter_subset _ _).trans sub
    have h : Nets.Sparse S (p.a*r) := fun x hx y hy => sep _ (hs hx) _ (hs hy)
    have k (x) (hx : x ∈ S) : dist x z.1 ≤ 2*p.a := by
      rw [dist_comm]
      exact (mem_filter.mp (mem_filter.mp hx).2).2.1
    apply (planar.packing (mul_pos a rp) h (by positivity) _ k).trans
    unfold overlap
    exact le_of_eq (by field_simp;ring)
  apply (incidence (A:=T) (L:=pairs p Y) (S:=Y.offDiag) (D:=overlap r) (w:=price A) (price_nn A)
    (fun x _ => filter_subset _ _) ?_).trans
  rotate_left
  · intro z hz
    convert! h z hz using 1
    congr 3
  have t := mul_le_mul_of_nonneg_left (total_price A Y)
    (show 0 ≤ overlap r by unfold overlap;positivity)
  apply t.trans
  exact le_of_eq (by ring)

def coefficient (r : ℝ) := 2*overlap r/strength A + 1/A.gap
theorem coefficient_pos (r : ℝ) : 0 < coefficient A r := by
  have := strength_pos A
  have := A.positive
  unfold coefficient overlap
  positivity

def constant (θ r : ℝ) := θ^2/coefficient A r
theorem constant_pos (r : ℝ) (t : 0 < θ) : 0 < constant A θ r :=
  div_pos (sq_pos_of_pos t) (coefficient_pos A r)

theorem local_bound (h : θ ≤ 1) (t : 0 < θ) (v : x ∈ Y) (b : e ≤ 1)
    (ok : ∀ q : ℝ, 0 ≤ q → HexS p.a q Y x → θ^2*e ≤ q^2) :
    θ^2*e ≤ work A Y x/strength A + if ¬HexS p.a (1/50) Y x then 1 else 0 := by
  have k := strength_pos A
  have d := work_nn A Y x
  split
  · linarith [div_nonneg d k.le, mul_le_mul_of_nonneg_left b (sq_nonneg θ),
      pow_le_pow_left₀ t.le h 2]
  next z =>
    have w := ok _ (sqrt_nonneg _) (refine_hex A v (not_not.mp z))
    rw [sq_sqrt (by positivity)] at w
    rwa [add_zero]

variable {α : Type}
theorem finite_bound (h : θ ≤ 1) (t : 0 < θ) (rp : 0 < r)
    (sep : Nets.Sparse Y (p.a*r)) (T : Finset α) (x : α → Plane) (z : α → ℝ)
    (inj : Set.InjOn x T) (sub : ∀ i ∈ T, x i ∈ Y) (b : ∀ i ∈ T, z i ≤ 1)
    (ok : ∀ i ∈ T, ∀ q : ℝ, 0 ≤ q → HexS p.a q Y (x i) → θ^2*z i ≤ q^2) :
    constant A θ r*(∑ i ∈ T, z i) ≤ delta p Y := by
  let B := T.filter (fun i => ¬HexS p.a (1/50) Y (x i))
  have e := sum_le_sum (s:=T) (fun i hi => local_bound A h t (sub _ hi) (b _ hi) (ok _ hi))
  rw [←mul_sum,sum_add_distrib,←sum_div,←sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ←sum_image inj] at e
  have a := total_work A (image_subset_iff.mpr sub) sep rp
  have k := div_le_div_of_nonneg_right a (strength_pos A).le
  have bad := (A.cfg Y).k2 (B.image x) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨sub _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  rw [card_image_of_injOn (inj.mono (coe_subset.mpr (filter_subset _ _))),mul_comm] at bad
  have q : (B.card:ℝ) ≤ delta p Y/A.gap := (le_div_iff₀ A.positive).mpr bad
  unfold constant
  rw [div_mul_eq_mul_div,div_le_iff₀ (coefficient_pos _ _),coefficient]
  unfold B at q
  apply e.trans
  apply (add_le_add k q).trans
  exact le_of_eq (by ring)

end SunHu.Defect.Hex

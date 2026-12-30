import SunHu.DefMesh

/-! The free area of a periodic triangulation with boundary overlaps of
measure zero. Every face that loses weight is in one of the periodic
balls about the fixed points. No valence bound is needed. -/
open LJ MeasureTheory Finset Real Filter
open scoped Classical
noncomputable section
namespace SunHu.Defect.Kernel

variable {M : ℝ} {ι : Type} {x : ι → Plane}

structure Faces (M : ℝ) (x : ι → Plane) where
  index : Type
  A : Finset index
  tile : index → Set Plane
  vertices : index → Finset ι
  triple : ∀ i ∈ A, (vertices i).card = 3
  small : ∀ i ∈ A, ∀ v ∈ vertices i, tile i ⊆ around M (x v) 2
  measurable : ∀ i ∈ A, MeasurableSet (tile i)
  unique : (A : Set index).Pairwise (Function.onFun (AEDisjoint (area M)) tile)

namespace Faces
variable (T : Faces M x)
def tiles := ⋃ i ∈ T.A, T.tile i
def J := (area M).real T.tiles
def AF (K : Finset ι) :=
  ∑ i ∈ T.A, (area M).real (T.tile i)*((T.vertices i \ K).card:ℝ)/3

theorem measurable_tiles : MeasurableSet T.tiles :=
  MeasurableSet.biUnion T.A.countable_toSet T.measurable

theorem sum_eq (p : 0 < M) {S : Finset T.index} (s : S ⊆ T.A) :
    (∑ i ∈ S, (area M).real (T.tile i)) = (area M).real (⋃ i ∈ S, T.tile i) := by
  let := area_finite p
  exact (measureReal_biUnion_finset₀ (T.unique.mono (coe_subset.mpr s))
    (fun i h => (T.measurable i (s h)).nullMeasurableSet)).symm

theorem J_le (p : 0 < M) : T.J ≤ M^2 := by
  let := area_finite p
  rw [←total_area p]
  exact measureReal_mono (Set.subset_univ _)

theorem lost (p : 0 < M) (K : Finset ι) :
    0 ≤ T.J - T.AF K ∧ T.J - T.AF K ≤ nearFee 2 * K.card := by
  let := area_finite p
  let B := T.A.filter (fun i => ∃ v ∈ K, v ∈ T.vertices i)
  let U := ⋃ v ∈ K, around M (x v) 2
  have h : (⋃ i ∈ B, T.tile i) ⊆ U := by
    intro y hy
    obtain ⟨i,t⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hi,hy⟩ := Set.mem_iUnion.mp t
    obtain ⟨a,v,hv,w⟩ := mem_filter.mp hi
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,T.small i a v w hy⟩⟩
  have z : (∑ i ∈ B, (area M).real (T.tile i)) ≤ nearFee 2 * K.card := by
    rw [T.sum_eq p (filter_subset _ _)]
    apply (measureReal_mono h (measure_ne_top _ _)).trans
    apply (measureReal_biUnion_finset_le K (fun v => around M (x v) 2)).trans
    apply (sum_le_sum (s:=K) (fun v _ => around_area p (x v) zero_le_two)).trans
    rw [sum_const,nsmul_eq_mul,nearFee,mul_comm]
  rw [J,tiles,←T.sum_eq p (Subset.refl T.A),AF,←sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i hi
    have m := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sdiff_subset (s:=T.vertices i) (t:=K)))
    rw [T.triple i hi,Nat.cast_ofNat] at m
    linarith [mul_le_mul_of_nonneg_left m
      (measureReal_nonneg (μ:=area M) (s:=T.tile i))]
  · apply le_trans _ z
    unfold B
    rw [sum_filter]
    apply sum_le_sum
    intro i hi
    split
    · exact sub_le_self _ (by positivity)
    next e =>
      have q : Disjoint (T.vertices i) K := disjoint_left.mpr
        (fun v hv h => e ⟨v,h,hv⟩)
      rw [sdiff_eq_self_of_disjoint q,T.triple i hi,Nat.cast_ofNat]
      linarith

variable {p : Powers} {r θ : ℝ} [Fintype ι]

def fromMesh (q : Hex.Mesh p M θ x) (mp : 2 < M) (s : θ ≤ 1/50) (rp : 0 < r)
    (sp : Separated (lift M x) r) : Faces M x where
  index := Finset (ι × Index)
  A := q.tags
  tile := q.sets
  vertices v := v.image Prod.fst
  triple := q.size mp s
  small := fun v _ => q.surrounds s v
  measurable := fun v _ => q.measurable v
  unique := fun _ _ _ _ ne => q.ae_disjoint s rp sp ne

end Faces



/-- Constants fixed before the period and the number of atoms. The
strict pair and pure-power minorant are the two static inputs. -/
structure Cut (p : Powers) where
  A : Thermal.Pairs p
  u : Minor p
  lo : ℝ
  r : ℝ
  θ : ℝ
  R : ℝ
  compressed : 1 < lo
  rp : 0 < r
  sm : r ≤ 1
  tp : 0 < θ
  tiny : θ ≤ 1/50
  large : 1 ≤ R
  cutoff : 50*u.C/(r^2*R^2) ≤ p.k₀/2

variable {p : Powers} {a : Cut p} {n : ℕ} {t : ℝ}

namespace Cut
variable (a : Cut p)
def U := a.R+2
theorem up : 0 ≤ a.U := by unfold U;linarith [a.large]

def d := Hex.constant a.A a.θ a.r
def c := min (a.d/(2*(1+nearFee a.U))) (a.u.coercive a.lo/2)

theorem dp : 0 < a.d := Hex.constant_pos _ _ a.tp
theorem near_nonneg : 0 ≤ nearFee a.U :=
  mul_nonneg (inv_nonneg.mpr unit_pos.le) (mul_nonneg (sq_nonneg _) Real.pi_pos.le)
theorem cp : 0 < a.c := by
  have := a.near_nonneg
  have := a.dp
  exact lt_min (by positivity) (half_pos (a.u.coercive_pos a.compressed))

theorem exists_of_minorants (A : Thermal.Pairs p) (u : Minor p)
    {lo r θ : ℝ} (l : 1 < lo) (s : 0 < r) (h : r ≤ 1)
    (positive : 0 < θ) (tiny : θ ≤ 1/50) :
    ∃ a : Cut p, a.lo = lo ∧ a.r = r ∧ a.θ = θ := by
  obtain ⟨R,b,k⟩ := u.cutoff s
  exact ⟨⟨A,u,lo,r,θ,R,l,s,h,positive,tiny,b,k⟩,rfl,rfl,rfl⟩

/-- Uniform periodic bound in Lemma 4.1. In particular no
finite-box lower bound with an unspecified surface term is required. -/
theorem coercive [Fintype ι] (ht : a.lo ≤ t) (mp : 0 < M)
    (sp : Separated (lift M x) a.r) {tiles : Set Plane}
    (mm : MeasurableSet tiles)
    (full : Hex.Filled M a.θ x (Hex.failed p M a.θ x) tiles) :
    a.c * complete M
      (∑ i ∈ (Hex.failed p M a.θ x)ᶜ, (Hex.error p M x i)^2)
      (Hex.failed p M a.θ x) tiles ≤ excess p t M x := by
  let D := ∑ i ∈ (Hex.failed p M a.θ x)ᶜ, (Hex.error p M x i)^2
  let failed := Hex.failed p M a.θ x
  have nn : 0 ≤ D := sum_nonneg (fun _ _ => sq_nonneg _)
  have w : a.d*(D+failed.card) ≤ excess p t M x :=
    Hex.compressed a.A a.u (by linarith [a.tiny]) a.tp a.rp mp sp
      (a.compressed.trans_le ht)
  have e := a.u.field_cost a.compressed ht mp a.rp a.sm a.large a.cutoff sp
    (raw_ground a.A mp a.rp sp)
  have z := uncovered mp a.up mm (Hex.coverage a.rp a.tiny le_rfl sp full)
  have P := a.near_nonneg
  have t₁ := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 2*(1+nearFee a.U))).mp
      (show a.c ≤ a.d/(2*(1+nearFee a.U)) from min_le_left _ _))
    (show 0 ≤ D+failed.card by positivity)
  have t₂ := mul_le_mul_of_nonneg_right
    (show a.c ≤ a.u.coercive a.lo/2 from min_le_right _ _)
    (measureReal_nonneg (μ:=area M) (s:=farSet M a.R x))
  change a.c*complete M D failed tiles ≤ _
  unfold complete
  change M^2 - (area M).real tiles ≤
      (area M).real (farSet M a.R x) + nearFee a.U*failed.card at z
  linarith only [w,e,t₁,t₂,mul_le_mul_of_nonneg_left z a.cp.le,
    mul_nonneg (mul_nonneg a.cp.le P) nn]
end Cut

def strain {n : ℕ} (failed : Finset (Fin n)) (δ : Fin n → ℝ) :=
  ∑ i ∈ failedᶜ, (δ i)^2

/-- The mean and its occupied triangular faces. All local costs are
computed from the point positions, including the defects and strain. -/
structure Mean (a : Cut p) (t M : ℝ) (n : ℕ) where
  x : Fin n → Plane
  K : Finset (Fin n)
  large : 2 < M
  valid : a.lo ≤ t
  sep : Separated (lift M x) a.r

namespace Mean
variable (y : Mean a t M n)

include y in
theorem mp : 0 < M := zero_lt_two.trans y.large

def mesh := Hex.mesh p y.mp a.tiny a.rp y.sep
def faces := Faces.fromMesh y.mesh y.large a.tiny a.rp y.sep
theorem filled : Hex.Filled M a.θ y.x (Hex.failed p M a.θ y.x) y.faces.tiles :=
  y.mesh.filled

def failed := Hex.failed p M a.θ y.x
def δ := Hex.error p M y.x
def D := strain y.failed y.δ
def L := complete M y.D y.failed y.faces.tiles
def E := energy p M (p.ell t) y.x
def AF := y.faces.AF y.K

theorem strain_nn : 0 ≤ y.D := by
  unfold D strain
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem local_cost : y.D ≤ y.L := by
  unfold L complete
  linarith [show (area M).real y.faces.tiles ≤ M^2 from y.faces.J_le y.mp,
    Nat.cast_nonneg (α:=ℝ) y.failed.card]

theorem coercive {c : ℝ} (hc : c ≤ a.c) :
    c*y.L ≤ y.E - p.chem t*n + p.g t*M^2 := by
  have w := a.coercive y.valid y.mp y.sep y.faces.measurable_tiles y.filled
  apply (mul_le_mul_of_nonneg_right hc (y.strain_nn.trans y.local_cost)).trans
  rw [excess,Fintype.card_fin] at w
  unfold L D strain failed δ E
  convert! w using 1
  congr 6
  exact Subsingleton.elim _ _

theorem weighted {C : ℝ} (h : nearFee 2 ≤ C) :
    |y.AF-M^2| ≤ y.L+C*y.K.card := by
  have a := y.faces.lost y.mp y.K
  have g := y.faces.J_le y.mp
  have e := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) y.K.card)
  have w : y.L = y.D + y.failed.card + M^2-y.faces.J := rfl
  rw [AF,abs_of_nonpos (by linarith)]
  linarith [y.strain_nn,Nat.cast_nonneg (α:=ℝ) y.failed.card]

end Mean

/-- Actual L from (4.4) for the finite period. Its occupied area is
the union of the closed mutual-neighbour triangles of the good stars. -/
def loss [Fintype ι] (p : Powers) (M θ : ℝ) (x : ι → Plane) :=
  let F := Hex.failed p M θ x
  complete M (∑ i ∈ Fᶜ, (Hex.error p M x i)^2) F (Hex.occupied M θ x F)

/-- First inequality of (4.1)'s static lemma for every separated
periodic configuration. No covering or block estimate is assumed. -/
theorem static41 (A : Thermal.Pairs p) (u : Minor p) {lo r θ : ℝ}
    (l : 1 < lo) (s : 0 < r) (h : r ≤ 1)
    (positive : 0 < θ) (tiny : θ ≤ 1/50) :
    ∃ c : ℝ, 0 < c ∧ ∀ t M : ℝ, lo ≤ t → 0 < M →
      ∀ (ι : Type) [Fintype ι] (x : ι → Plane), Separated (lift M x) r →
        c * loss p M θ x ≤ excess p t M x := by
  obtain ⟨a,rfl,rfl,rfl⟩ := Cut.exists_of_minorants A u l s h positive tiny
  exact ⟨a.c,a.cp,fun _ _ ht mp _ _ _ sep => a.coercive ht mp sep
    (Hex.occupied_measurable _ _ _ _) (Hex.occupied_filled _ _ _ _)⟩


def J [Fintype ι] (p : Powers) (M θ : ℝ) (x : ι → Plane) :=
  (area M).real (Hex.occupied M θ x (Hex.failed p M θ x))

def freeArea {r : ℝ} [Fintype ι] (p : Powers) (θ : ℝ) (x : ι → Plane) (K : Finset ι)
    (mp : 2 < M) (s : θ ≤ 1/50) (rp : 0 < r) (sp : Separated (lift M x) r) :=
  (Faces.fromMesh (Hex.mesh p (zero_lt_two.trans mp) s rp sp) mp s rp sp).AF K

theorem Mean.area_exact (y : Mean a t M n) : y.faces.J = J p M a.θ y.x :=
  y.mesh.area_exact

theorem Mean.loss_exact (y : Mean a t M n) : y.L = loss p M a.θ y.x := by
  change y.D + (y.failed.card:ℝ) + M^2 - y.faces.J = _
  rw [y.area_exact]
  unfold D strain failed δ loss complete J
  congr 7
  exact Subsingleton.elim _ _

/-- Both estimates in Lemma 4.1, uniformly in the fixed set. The area
AF is the sum over actual lifted triangles in the cell with weight
one third per free vertex. Distinct lifts meet only on null sets. -/
theorem lemma41 (A : Thermal.Pairs p) (u : Minor p) {lo r θ : ℝ}
    (l : 1 < lo) (s : 0 < r) (h : r ≤ 1)
    (positive : 0 < θ) (tiny : θ ≤ 1/50) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t M : ℝ, lo ≤ t → ∀ mp : 2 < M,
      ∀ (ι : Type) [Fintype ι] (x : ι → Plane) (sp : Separated (lift M x) r) (K : Finset ι),
        c * loss p M θ x ≤ excess p t M x ∧
        0 ≤ J p M θ x - freeArea p θ x K mp tiny s sp ∧
        J p M θ x - freeArea p θ x K mp tiny s sp ≤ C*K.card := by
  obtain ⟨c,cp,w⟩ := static41 A u l s h positive tiny
  have d : 0 < nearFee 2 := by unfold nearFee; have := unit_pos;positivity
  refine ⟨c,nearFee 2,cp,d,?_⟩
  intro t M ht mp κ _ x sp K
  have g := zero_lt_two.trans mp
  let q := Hex.mesh p g tiny s sp
  let T := Faces.fromMesh q mp tiny s sp
  refine ⟨w _ _ ht g _ _ sp,?_⟩
  have e : T.J = J p M θ x := q.area_exact
  rw [←e]
  exact T.lost g K

end SunHu.Defect.Kernel

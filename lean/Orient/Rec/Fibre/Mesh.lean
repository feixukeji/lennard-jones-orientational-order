import Orient.Rec.Fibre.Signals
import Orient.Rigid.Energy

/-! The half-open cells in the averaging formula are decomposed into two
open triangles up to a null set. Both have the same strictly positive area. -/
noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical Topology
namespace Orient.Rec.Fibre.Mesh
open Rigid

def U : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0 - (Real.sqrt 3)⁻¹ • EuclideanSpace.proj 1
def V : Plane →L[ℝ] ℝ := (2/Real.sqrt 3) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)

lemma U_eq (x : Plane) : U x = x 0 - (Real.sqrt 3)⁻¹*x 1 := rfl
lemma V_eq (x : Plane) : V x = 2/Real.sqrt 3*x 1 := rfl
@[simp] lemma U_T (i : Lattice) : U (T i) = i.1 := by
  simp [U_eq,T,triPoint]
  field_simp
  ring
@[simp] lemma V_T (i : Lattice) : V (T i) = i.2 := by
  simp [V_eq,T,triPoint]
  field_simp

def tile (n : ℝ) := {x : Plane | 0 < U x ∧ U x < n ∧ 0 < V x ∧ V x < n}
def tri := {x : Plane | 0 < U x ∧ 0 < V x ∧ U x+V x < 1}
def lo (i j : ℕ) : Lattice := (i,j)
def hi (i j : ℕ) : Lattice := ((i:ℤ)+1,(j:ℤ)+1)
def lower (i j : ℕ) := {x | x-T (lo i j) ∈ tri}
def upper (i j : ℕ) := {x | T (hi i j)-x ∈ tri}
def piece (i j : ℕ) := lower i j ∪ upper i j

lemma tile_open (n) : IsOpen (tile n) := (isOpen_lt continuous_const U.continuous).inter
  ((isOpen_lt U.continuous continuous_const).inter ((isOpen_lt continuous_const V.continuous).inter
    (isOpen_lt V.continuous continuous_const)))

lemma tri_open : IsOpen tri := (isOpen_lt continuous_const U.continuous).inter
  ((isOpen_lt continuous_const V.continuous).inter
    (isOpen_lt (U.continuous.add V.continuous) continuous_const))

lemma lower_open (i j) : IsOpen (lower i j) :=
  tri_open.preimage (continuous_id.sub continuous_const)

lemma upper_open (i j) : IsOpen (upper i j) :=
  tri_open.preimage (continuous_const.sub continuous_id)

lemma tile_bounded (n : ℝ) : Bornology.IsBounded (tile n) := by
  apply (show Bornology.IsBounded (Metric.closedBall (0:Plane) (2*n)) from
    Metric.isBounded_closedBall).subset
  rintro x ⟨a,b,c,d⟩
  have e : x = (U x) • T (1,0) + (V x) • T (0,1) := by
    apply plane_ext <;> simp [U_eq,V_eq,T,triPoint] <;> field_simp
    ring
  rw [mem_closedBall_zero_iff]
  conv_lhs => rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg a.le,Real.norm_of_nonneg c.le,
    show ‖T (1,0)‖ = 1 from unit_norm 0,show ‖T (0,1)‖ = 1 from unit_norm 1]
  linarith

lemma tile_shape : FixedShape (tile 1) := by
  have c : Convex ℝ (tile 1) :=
    (convex_halfSpace_gt U.isLinear 0).inter ((convex_halfSpace_lt U.isLinear 1).inter
      ((convex_halfSpace_gt V.isLinear 0).inter (convex_halfSpace_lt V.isLinear 1)))
  have m : ((1/2:ℝ) • T (1,1)) ∈ tile 1 := by norm_num [tile]
  exact ⟨tile_bounded _,c.isConnected ⟨_,m⟩,1,fun _ => tile 1,by
      ext x; simp only [mem_iUnion]; exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩,
    fun _ => ⟨tile_open _,c⟩⟩

lemma scale {n : ℝ} (h : 0 < n) : dilation 0 n 0 (tile 1) = tile n := by
  have z (x) : rotP 0 x = x := by apply plane_ext <;> simp [rotP_apply0,rotP_apply1]
  ext x
  constructor
  · rintro ⟨y,⟨a,b,c,d⟩,rfl⟩
    simp only [tile,mem_ofPred_eq,z,zero_add,map_smul,smul_eq_mul]
    exact ⟨by positivity,mul_lt_of_lt_one_right h b,by positivity,mul_lt_of_lt_one_right h d⟩
  rintro ⟨a,b,c,d⟩
  refine ⟨n⁻¹ • x,?_,by dsimp only; rw [z,zero_add,smul_inv_smul₀ h.ne']⟩
  simp only [tile,mem_ofPred_eq,map_smul,smul_eq_mul,inv_mul_lt_iff₀ h,mul_one]
  exact ⟨by positivity,b,by positivity,d⟩

lemma area_pos : 0 < volume.real tri := by
  have m : ((1/4:ℝ) • T (1,1)) ∈ tri := by norm_num [tri]
  have sub : tri ⊆ tile 1 := by
    rintro x ⟨a,b,c⟩; exact ⟨a,by linarith,b,by linarith⟩
  exact ENNReal.toReal_pos (tri_open.measure_pos volume ⟨_,m⟩).ne'
    ((tile_bounded 1).subset sub).measure_lt_top.ne

lemma lower_area (i j) : volume.real (lower i j) = volume.real tri := by
  have e : lower i j = (fun x => x + -T (lo i j)) ⁻¹' tri := by ext; simp [lower,sub_eq_add_neg]
  rw [measureReal_def,e,measure_preimage_add_right]; rfl

lemma upper_area (i j) : volume.real (upper i j) = volume.real tri := by
  have e : upper i j = Neg.neg ⁻¹' ((fun x => x + T (hi i j)) ⁻¹' tri) := by
    ext; simp [upper,sub_eq_add_neg,add_comm]
  rw [measureReal_def,e,Measure.measure_preimage_neg,measure_preimage_add_right]; rfl

lemma lower_iff {x i j} : x ∈ lower i j ↔
    i < U x ∧ j < V x ∧ U x + V x < (i:ℝ)+j+1 := by
  simp only [lower,mem_ofPred_eq,tri,map_sub,U_T,V_T,lo,Int.cast_natCast]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma upper_iff {x i j} : x ∈ upper i j ↔
    U x < (i:ℝ)+1 ∧ V x < (j:ℝ)+1 ∧ (i:ℝ)+j+1 < U x + V x := by
  simp only [upper,mem_ofPred_eq,tri,map_sub,U_T,V_T,hi,Int.cast_add,Int.cast_one,Int.cast_natCast]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma split (i j) : Disjoint (lower i j) (upper i j) :=
  Set.disjoint_left.mpr fun _ a b => (lower_iff.mp a).2.2.not_gt (upper_iff.mp b).2.2

lemma bounds {x i j} (h : x ∈ piece i j) :
    i < U x ∧ U x < (i:ℝ)+1 ∧ j < V x ∧ V x < (j:ℝ)+1 := by
  rcases h with h|h
  · obtain ⟨a,b,c⟩ := lower_iff.mp h
    exact ⟨a,by linarith,b,by linarith⟩
  obtain ⟨a,b,c⟩ := upper_iff.mp h
  exact ⟨by linarith,a,by linarith,b⟩

lemma subset {n i j : ℕ} (a : i < n) (b : j < n) : piece i j ⊆ tile n := by
  intro x hx
  obtain ⟨c,d,e,f⟩ := bounds hx
  exact ⟨lt_of_le_of_lt (by positivity) c,d.trans_le (by exact_mod_cast a),
    lt_of_le_of_lt (by positivity) e,f.trans_le (by exact_mod_cast b)⟩

lemma floor_eq {x i j} (h : x ∈ piece i j) : ⌊U x⌋₊ = i ∧ ⌊V x⌋₊ = j :=
  ⟨Nat.floor_eq_iff (by linarith [(bounds h).1,Nat.cast_nonneg (α := ℝ) i]) |>.mpr
    ⟨(bounds h).1.le,(bounds h).2.1⟩,
    Nat.floor_eq_iff (by linarith [(bounds h).2.2.1,Nat.cast_nonneg (α := ℝ) j]) |>.mpr
      ⟨(bounds h).2.2.1.le,(bounds h).2.2.2⟩⟩

lemma avoids (L : Plane →L[ℝ] ℝ) (y) (hy : L y = 1) :
    ∀ᵐ x ∂volume, ∀ i : ℕ, L x ≠ i := by
  have h : L.toLinearMap.ker ≠ ⊤ := by
    intro e
    have z : y ∈ L.toLinearMap.ker := e ▸ Submodule.mem_top
    exact one_ne_zero (hy.symm.trans z)
  refine ae_all_iff.mpr fun i => ae_iff.mpr ?_
  have e : {x | ¬L x ≠ i} = (fun x => x + -((i:ℝ) • y)) ⁻¹' (L.toLinearMap.ker : Set Plane) := by
    ext x
    simp [hy,← sub_eq_add_neg,sub_eq_zero]
  rw [e,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ h

lemma partition (n : ℕ) : tile n =ᵐ[volume] ⋃ i ∈ Finset.range n, ⋃ j ∈ Finset.range n, piece i j := by
  filter_upwards [avoids U (T (1,0)) (by simp),avoids V (T (0,1)) (by simp),
    avoids (U+V) (T (1,0)) (by simp)] with x a b c
  apply propext
  constructor
  · rintro ⟨l,r,m,s⟩
    let i := ⌊U x⌋₊
    let j := ⌊V x⌋₊
    apply mem_iUnion₂.mpr
    refine ⟨i,Finset.mem_range.mpr ((Nat.floor_lt l.le).mpr r),mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr ((Nat.floor_lt m.le).mpr s),?_⟩⟩
    rcases lt_or_gt_of_ne (show U x+V x ≠ (i:ℝ)+j+1 by simpa using c (i+j+1)) with t|t
    · exact .inl (lower_iff.mpr ⟨lt_of_le_of_ne (Nat.floor_le l.le) (a _).symm,
        lt_of_le_of_ne (Nat.floor_le m.le) (b _).symm,t⟩)
    exact .inr (upper_iff.mpr ⟨Nat.lt_floor_add_one _,Nat.lt_floor_add_one _,t⟩)
  intro t
  obtain ⟨i,hi,w⟩ := mem_iUnion₂.mp t
  obtain ⟨j,hj,f⟩ := mem_iUnion₂.mp w
  exact subset (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) f

end Orient.Rec.Fibre.Mesh

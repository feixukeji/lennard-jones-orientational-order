import SunHu.DefStarCost

/-! Replicate the period, keeping all centres whose required
neighbours also occur in the finite array. The proportion of
discarded copies tends to zero for any choice of period Kernel.lifts. -/
open LJ LJ.Low Finset Real Filter Topology Metric
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex
open Kernel (Index)

def interior (T : Finset Index) (n : ℕ) :=
  (block n).filter (fun z => ∀ d ∈ T, z-d ∈ block n)

def boundary (T : Finset Index) := ∑ d ∈ T, 2*Gen.supN d

theorem boundary_card (T : Finset Index) (n : ℕ) :
    n^2 ≤ (interior T n).card + boundary T*n := by
  let B := block n \ interior T n
  let f := fun d => (block n).filter (fun z => z-d ∉ block n)
  have sub : B ⊆ T.biUnion f := by
    intro z h
    obtain ⟨z₀,z₁⟩ := mem_sdiff.mp h
    by_contra bad
    apply z₁
    exact mem_filter.mpr ⟨z₀,fun d hd => by
      by_contra ne
      exact bad (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨z₀,ne⟩⟩)⟩
  have b : B.card ≤ boundary T*n := by
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    rw [boundary,sum_mul]
    exact sum_le_sum (fun d _ => (Gen.exits_block n d).1)
  have e : B.card+(interior T n).card = n^2 :=
    (card_sdiff_add_card_eq_card (filter_subset _ _)).trans (card_block n)
  omega

theorem density (T : Finset Index) :
    Tendsto (fun n : ℕ => ((interior T n).card:ℝ)/(n:ℝ)^2) atTop (𝓝 1) := by
  have a := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (boundary T:ℝ)
  have e := a.const_sub 1
  rw [mul_zero,sub_zero] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    have r : 0 < (n:ℝ) := by exact_mod_cast p
    have t : (n:ℝ)^2 ≤ (interior T n).card + (boundary T:ℝ)*n := by
      exact_mod_cast boundary_card T n
    field_simp
    linarith
  · exact Eventually.of_forall (fun n => div_le_one_of_le₀ (by
      exact_mod_cast (card_filter_le (block n) _).trans (card_block n).le) (sq_nonneg _))


variable {p : Powers} {ι : Type} {M r : ℝ} {x : ι → Plane}

def rescale (p : Powers) (M : ℝ) (x : ι → Plane) (v : ι × Index) :=
  p.a • Kernel.lift M x v

def lattice (p : Powers) (M : ℝ) (x : ι → Plane) := Set.range (rescale p M x)

def offset (p : Powers) (M : ℝ) (d : Index) := p.a • triHom M d

theorem translate (p : Powers) (M : ℝ) (x : ι → Plane) (i : ι) (v d : Index) :
    rescale p M x (i,v)-offset p M d = rescale p M x (i,v-d) := by
  simp only [rescale,Kernel.lift,offset,map_sub,←smul_sub,add_sub_assoc]

theorem center (p : Powers) (M : ℝ) (x : ι → Plane) (i : ι) (d : Index) :
    rescale p M x (i,d) = p.a • x i + offset p M d := by
  simp [rescale,offset,Kernel.lift,smul_add]

theorem sep (p : Powers) (h : Kernel.Separated (Kernel.lift M x) r) :
    Kernel.Separated (rescale p M x) (p.a*r) := by
  intro v w ne
  rw [rescale,rescale,dist_smul₀,Real.norm_eq_abs,abs_of_pos p.a_pos]
  exact mul_lt_mul_of_pos_left (h _ _ ne) p.a_pos

theorem injection (p : Powers) (rp : 0 < r) (h : Kernel.Separated (Kernel.lift M x) r) :
    Function.Injective (rescale p M x) := by
  intro i j e
  by_contra ne
  have k := (sep p h) i j ne
  rw [e,dist_self] at k
  exact not_lt.mpr (mul_pos p.a_pos rp).le k

theorem offset_finite [Fintype ι] (p : Powers) (mp : 0 < M) (x : ι → Plane) :
    ∃ T : Finset Index, ∀ i k : ι, ∀ d : Index,
      ‖rescale p M x (k,d)-p.a • x i‖ ≤ 13/10*p.a → -d ∈ T := by
  have b : IsClosedEmbedding (offset p M) := by
    apply isClosedEmbedding_of_pairwise_le_dist (mul_pos p.a_pos mp)
    intro i k ne
    rw [dist_eq_norm,offset,offset,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos p.a_pos]
    exact mul_le_mul_of_nonneg_left (norm_triPoint_pos mp (sub_ne_zero.mpr ne)) p.a_pos.le
  let f := fun i k : ι => offset p M ⁻¹' closedBall (p.a • x i-p.a • x k) (13/10*p.a)
  have s : (⋃ i, ⋃ k, f i k).Finite :=
    Set.finite_iUnion (fun _ => Set.finite_iUnion fun _ =>
      (b.isCompact_preimage (isCompact_closedBall _ _)).finite_of_discrete)
  refine ⟨s.toFinset.image Neg.neg,?_⟩
  intro i k d h
  apply mem_image_of_mem
  apply s.mem_toFinset.mpr
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,?_⟩⟩
  change dist (offset p M d) (p.a • x i-p.a • x k) ≤ 13/10*p.a
  rw [dist_eq_norm,show offset p M d-(p.a • x i-p.a • x k) =
    rescale p M x (k,d)-p.a • x i by rw [center];abel]
  exact h


variable [Fintype ι] {n : ℕ}

def copy (p : Powers) (M : ℝ) (x : ι → Plane) (n : ℕ)
    (z : ι × ↥(block n)) := rescale p M x (z.1,z.2.val)

def array (p : Powers) (M : ℝ) (x : ι → Plane) (n : ℕ) := im (copy p M x n)

theorem present {z : Plane} :
    z ∈ array p M x n ↔ ∃ i : ι, ∃ v ∈ block n, rescale p M x (i,v) = z := by
  constructor
  · intro h
    obtain ⟨⟨i,v⟩,_,rfl⟩ := mem_image.mp h
    exact ⟨i,v.val,v.property,rfl⟩
  · rintro ⟨i,v,h,rfl⟩
    exact mem_image.mpr ⟨(i,⟨v,h⟩),mem_univ _,rfl⟩

theorem sparse (p : Powers) (h : Kernel.Separated (Kernel.lift M x) r) (n : ℕ) :
    Nets.Sparse (array p M x n) (p.a*r) := by
  intro a ha b hb ne
  obtain ⟨i,v,_,rfl⟩ := present.mp ha
  obtain ⟨k,w,_,rfl⟩ := present.mp hb
  exact sep p h _ _ (fun e => ne (congrArg _ e))

omit [Fintype ι] in
theorem copy_injective (p : Powers) (rp : 0 < r) (h : Kernel.Separated (Kernel.lift M x) r)
    (n : ℕ) : Function.Injective (copy p M x n) := by
  intro a b e
  have z := Prod.mk.inj (injection p rp h
    (show rescale p M x (a.1,a.2.val) = rescale p M x (b.1,b.2.val) from e))
  exact Prod.ext z.1 (Subtype.ext z.2)

theorem array_energy (p : Powers) (rp : 0 < r) (h : Kernel.Separated (Kernel.lift M x) r)
    (n : ℕ) :
    delta p (array p M x n) = Kernel.blockEnergy p 1 M x n -
      p.e*(Fintype.card ι:ℝ)*n^2 := by
  have u := copy_injective p rp h n
  rw [delta,array,EF_im' _ _ u,card_im u,Fintype.card_prod,Fintype.card_coe,card_block]
  push_cast
  congr 1
  · simp only [HF,copy,rescale,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos p.a_pos,
      Kernel.blockEnergy,Kernel.pair,Kernel.field,one_mul,Powers.potential,
      Powers.ell,one_rpow,mul_one]
    apply congrArg (fun a : ℝ => 1/2*a)
    exact sum_comm
  · ring


def Contains (p : Powers) (M : ℝ) (x : ι → Plane) (T : Finset Index) :=
  ∀ i k : ι, ∀ d : Index, ‖rescale p M x (k,d)-p.a • x i‖ ≤ 13/10*p.a → -d ∈ T

theorem transfer {T : Finset Index} (h : Contains p M x T)
    {v : Index} (k : v ∈ interior T n) (i : ι) {q : ℝ}
    (b : HexS p.a q (array p M x n) (rescale p M x (i,v))) :
    HexS p.a q (lattice p M x) (p.a • x i) := by
  let w := offset p M v
  rw [center] at b
  obtain ⟨f,a,t,e,c,d⟩ := b
  have eq (y : Plane) : (y-w)-p.a • x i = y-(p.a • x i+w) := by abel
  refine ⟨fun j => f j-w,?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨s,l,_,u⟩ := present.mp (a j).1
    refine ⟨⟨(s,l-v),?_⟩,?_⟩
    · rw [←translate,u]
    · intro z
      apply (a j).2
      exact (sub_eq_iff_eq_add.mp z)
  · intro y hy ne near
    have m : y+w ∈ array p M x n := by
      obtain ⟨⟨l,j⟩,rfl⟩ := hy
      have e := (mem_filter.mp k).2 (-j) (h i l j near)
      rw [sub_neg_eq_add,add_comm] at e
      refine present.mpr ⟨l,j+v,e,?_⟩
      rw [←sub_eq_iff_eq_add,translate,add_sub_cancel_right]
    obtain ⟨j,g⟩ := t (y+w) m (fun h => ne (add_right_cancel h))
      (by rw [add_sub_add_right_eq_sub];exact near)
    exact ⟨j,sub_eq_iff_eq_add.mpr g⟩
  · intro j
    rw [eq]
    exact e j
  · intro j
    rw [sub_sub_sub_cancel_right]
    exact c j
  · intro j
    rw [eq,eq]
    exact d j

end SunHu.Defect.Hex

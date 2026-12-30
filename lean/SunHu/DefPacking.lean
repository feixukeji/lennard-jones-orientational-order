import SunHu.DefPatch

/-! Planar area estimates for buffers, occupied cells, and the
distance sum J*. Quotient metrics can be used by taking a nearest
period lift about each centre. -/
open Finset Real Metric MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Defect

def Planar (α : Type*) [MetricSpace α] :=
  ∀ x : α, ∃ L : α → LJ.Plane, (∀ y, ‖L y‖ = dist y x) ∧
     ∀ y z, dist y z ≤ dist (L y) (L z)

theorem planar : Planar LJ.Plane :=
  fun x => ⟨fun y => y-x,fun y => (dist_eq_norm y x).symm,
    fun y z => (dist_sub_right y z x).symm.le⟩

theorem closed_area (x : LJ.Plane) {r : ℝ} (p : 0 ≤ r) :
    volume.real (closedBall x r) = r^2 * π := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal Real.pi_pos.le]

variable {α : Type*} [MetricSpace α] {κ : ℕ → Type*}

theorem Planar.packing (m : Planar α) {T : Finset α} {r R : ℝ} (rp : 0 < r)
    (sep : Nets.Sparse T r) (p : 0 ≤ R) (x : α) (b : ∀ y ∈ T, dist y x ≤ R) :
    (T.card:ℝ) ≤ ((2*R+r)/r)^2 := by
  obtain ⟨L,z,d⟩ := m x
  let B := fun y => closedBall (L y) (r/2)
  have a : (T:Set α).PairwiseDisjoint B := by
    intro y hy w hw ne
    apply Set.disjoint_left.mpr
    intro v e t
    have k := (sep y hy w hw ne).trans_le (d y w)
    linarith [dist_triangle_left (L y) (L w) v,mem_closedBall.mp e,mem_closedBall.mp t]
  have sub : (⋃ y ∈ T, B y) ⊆ closedBall 0 (R+r/2) := by
    intro v hv
    obtain ⟨y,h⟩ := Set.mem_iUnion.mp hv
    obtain ⟨h,t⟩ := Set.mem_iUnion.mp h
    rw [mem_closedBall_zero_iff]
    have e := mem_closedBall_iff_norm.mp t
    have g := b y h
    rw [←z] at g
    exact (norm_le_norm_sub_add v (L y)).trans (by linarith)
  have k := measureReal_mono (μ:=volume) sub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset a (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne),
    closed_area _ (by positivity)] at k
  simp only [B,closed_area _ (half_pos rp).le,sum_const,nsmul_eq_mul] at k
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos rp)]
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith

theorem Geometry.grid_of_centers (g : Geometry) (m : Planar α)
    {K : Finset α} (cell : ∀ e, α → κ e)
    (center : ∀ e, κ e → α) {D r : ℝ} (dp : 0 ≤ D) (rp : 0 < r)
    (close : ∀ e x, dist (center e (cell e x)) x ≤ D*2^e)
    (gap : ∀ e (i j : κ e), i ≠ j → r*2^e < dist (center e i) (center e j))
    {Z : ℕ} (cap : ((2*(1+g.d+D)+r)/r)^2 ≤ Z) :
    g.Grid K cell Z := by
  intro e x
  let T := (K.filter (fun y => dist y x ≤ (1+g.d)*2^e)).image (cell e)
  have inj : Function.Injective (center e) := by
    intro i j t
    by_contra h
    have v := gap e i j h
    rw [t,dist_self] at v
    exact (not_lt_of_ge (by positivity)) v
  let S := T.image (center e)
  have s : Nets.Sparse S (r*2^e) := by
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact gap e i j (fun eq => ne (by rw [eq]))
  have t (y) (hy : y ∈ S) : dist y x ≤ (1+g.d+D)*2^e := by
    obtain ⟨i,w,rfl⟩ := mem_image.mp hy
    obtain ⟨v,a,rfl⟩ := mem_image.mp w
    linarith [(mem_filter.mp a).2,close e v,dist_triangle (center e (cell e v)) v x]
  have b := m.packing (by positivity) s (by have := g.dpos; positivity) x t
  rw [show (2*((1+g.d+D)*2^e)+r*2^e)/(r*2^e) =
    (2*(1+g.d+D)+r)/r by field_simp] at b
  have k : S.card = T.card := card_image_of_injective _ inj
  rw [k] at b
  exact Nat.cast_le.mp (b.trans cap)


theorem Geometry.fixed_from_buffer (g : Geometry) (m : Planar α) {β : ℝ}
    (u : Marks α) (K : Finset α) {r R : ℝ} (rp : 0 < r) (dp : 0 ≤ R)
    (scale : R ≤ g.R β 0) (sep : Nets.Sparse K r)
    (status : ∀ y ∈ K, (∃ x ∈ u.failures, dist y x ≤ R) ∨ ∃ a ∈ u.selected, a.2 = y)
    {Z : ℕ} (z : ((2*R+r)/r)^2 ≤ Z) :
    g.Fixed β u K Z := by
  refine ⟨?_,fun x => K.filter fun y => dist y x ≤ R,?_,?_⟩
  · intro y hy
    rcases status y hy with ⟨x,h,d⟩|a
    · exact Or.inl ⟨x,h,d.trans scale⟩
    · exact Or.inr a
  · intro x _
    have k : Nets.Sparse (K.filter fun y => dist y x ≤ R) r :=
      fun y hy w hw => sep y (mem_filter.mp hy).1 w (mem_filter.mp hw).1
    exact Nat.cast_le.mp ((m.packing rp k dp x (fun _ h => (mem_filter.mp h).2)).trans z)
  · intro y h
    apply mem_union.mpr
    rcases status y h with ⟨x,w,d⟩|a
    · exact Or.inl (mem_biUnion.mpr ⟨x,w,mem_filter.mpr ⟨h,d⟩⟩)
    · exact Or.inr (mem_image.mpr a)

/-- Dyadic depth decomposition with one full packing estimate per
occupied cell. The distances are in units of the lattice spacing. -/
theorem depth_bound (m : Planar α) (K F : Finset α) (cell : ∀ e, α → κ e) (n : ℕ)
    {r D : ℝ} (rp : 0 < r) (dp : 0 ≤ D) (sep : Nets.Sparse F r)
    (center : ∀ e, κ e → α) (close : ∀ e x, dist x (center e (cell e x)) ≤ D*2^e)
    (d : α → ℝ) (pos : ∀ x ∈ F, 0 ≤ d x)
    (hit : ∀ x ∈ F, ∃ z ∈ K, dist x z ≤ d x)
    (top : ∀ x ∈ F, 1+d x < 2^(n+1)) :
    (∑ x ∈ F, 1/(1+d x)^2) ≤ ((2*(2+D)+r)/r)^2*Geometry.cells K cell n := by
  have choose_level : ∀ x, ∃ a : ℕ, x ∈ F →
      (2:ℝ)^a ≤ 1+d x ∧ 1+d x < 2^(a+1) := by
    intro x
    by_cases h : x ∈ F
    · obtain ⟨i,e⟩ := exists_nat_pow_near
        (le_add_of_nonneg_right (pos x h)) (show (1:ℝ)<2 by norm_num)
      exact ⟨i,fun _ => e⟩
    · exact ⟨0,fun b => (h b).elim⟩
  choose level h using choose_level
  have inrange (x) (hx : x ∈ F) : level x ∈ range (n+1) := by
    rw [mem_range]
    by_contra! a
    exact (top x hx).not_ge ((pow_le_pow_right₀ one_le_two a).trans (h x hx).1)
  let M := ((2*(2+D)+r)/r)^2
  rw [←sum_fiberwise_of_maps_to inrange,Geometry.cells,mul_sum]
  apply sum_le_sum
  intro a _
  let V := F.filter (fun x => level x = a)
  let A := K.image (cell a)
  let B := fun t => V.filter (fun x => dist x (center a t) ≤ (2+D)*2^a)
  have sub : V ⊆ A.biUnion B := by
    intro x hx
    obtain ⟨hy,l⟩ := mem_filter.mp hx
    obtain ⟨z,b,w⟩ := hit x hy
    have t := (h x hy).2
    rw [l,pow_succ] at t
    refine mem_biUnion.mpr ⟨cell a z,mem_image.mpr ⟨z,b,rfl⟩,mem_filter.mpr ⟨hx,?_⟩⟩
    linarith [dist_triangle x z (center a (cell a z)),close a z]
  have cap (t) (_ : t ∈ A) : ((B t).card:ℝ) ≤ M*(2^a)^2 := by
    have sa : Nets.Sparse (B t) r :=
      fun _ i _ j => sep _ (mem_filter.mp (mem_filter.mp i).1).1 _
        (mem_filter.mp (mem_filter.mp j).1).1
    apply (m.packing rp sa (by positivity : 0 ≤ (2+D)*2^a)
      (center a t) (fun _ h => (mem_filter.mp h).2)).trans
    unfold M
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right rp]
    linarith [le_mul_of_one_le_right rp.le (one_le_pow₀ (n:=a) (one_le_two : (1:ℝ) ≤ 2))]
  have v : (V.card:ℝ) ≤ A.card * (M*(2^a)^2) := by
    have e := (card_le_card sub).trans card_biUnion_le
    have u := (Nat.cast_le (α:=ℝ)).mpr e
    rw [Nat.cast_sum] at u
    apply u.trans
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum cap
  have point (x) (hx : x ∈ V) : 1/(1+d x)^2 ≤ 1/((2:ℝ)^a)^2 := by
    obtain ⟨b,l⟩ := mem_filter.mp hx
    have q := (h x b).1
    rw [l] at q
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) q 2)
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul]
  change (V.card:ℝ)*(1/((2:ℝ)^a)^2) ≤ M*A.card
  rw [←div_eq_mul_one_div,div_le_iff₀ (by positivity)]
  linarith

end SunHu.Defect

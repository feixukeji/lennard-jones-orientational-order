import SunHu.DefWedge

/-! The coverage required in Lemma 4.1 follows directly from the
nearest-particle fan. At a point within R of a particle it is sufficient
to check failure centres out to R+2, independently of the period. -/
open LJ LJ.Low LJ.Local Real Finset Metric
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex
open Kernel (Index)

variable {p : Powers} {ι : Type} {M θ r R U : ℝ} {x : ι → Plane}

theorem raw_test {i : ι} (h : test p M x i θ) :
    HexS 1 θ (Set.range (Kernel.lift M x)) (x i) := by
  have t := HexS.scale (inv_pos.mpr p.a_pos) h
  have e : ((fun z => p.a⁻¹ • z) '' lattice p M x) = Set.range (Kernel.lift M x) := by
    ext z
    rw [lattice,←Set.range_comp]
    simp only [Function.comp_def,rescale,inv_smul_smul₀ p.a_pos.ne']
  rwa [inv_mul_cancel₀ p.a_pos.ne',inv_smul_smul₀ p.a_pos.ne',e] at t

theorem lifted_test {a : ι × Index} (h : test p M x a.1 θ) :
    HexS 1 θ (Set.range (Kernel.lift M x)) (Kernel.lift M x a) := by
  apply HexS_add (t:=triHom M a.2) _ (raw_test h)
  intro z
  constructor
  · rintro ⟨⟨i,d⟩,e⟩
    refine ⟨(i,d-a.2),?_⟩
    simp only [Kernel.lift,map_sub] at e ⊢
    rw [←add_sub_assoc,e,add_sub_cancel_right]
  · rintro ⟨⟨i,d⟩,rfl⟩
    refine ⟨(i,d+a.2),?_⟩
    simp [Kernel.lift,map_add,add_assoc]

theorem nearest (sp : Kernel.Separated (Kernel.lift M x) r) (rp : 0 < r)
    (z : Plane) (i : ι × Index) :
    ∃ a, ∀ b, dist z (Kernel.lift M x a) ≤ dist z (Kernel.lift M x b) := by
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  have t := isClosedEmbedding_of_pairwise_le_dist (f:=Kernel.lift M x) rp
    (fun i j ne => (sp i j ne).le)
  obtain ⟨_,⟨a,rfl⟩,d⟩ := t.isClosed_range.exists_infDist_eq_dist ⟨_,i,rfl⟩ z
  refine ⟨a,?_⟩
  intro b
  rw [←d]
  exact infDist_le_dist_of_mem (Set.mem_range_self _)

def edge (θ : ℝ) (v : Plane) := |‖v‖^2-1| ≤ θ

theorem edge_short {v : Plane} (s : θ ≤ 1/50) (h : edge θ v) : ‖v‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  linarith [(abs_le.mp h).2]

theorem fan {z : Plane} {a : ι × Index}
    (g : HexS 1 θ (Set.range (Kernel.lift M x)) (Kernel.lift M x a))
    (near : ∀ b, dist z (Kernel.lift M x a) ≤ dist z (Kernel.lift M x b))
    (s : θ ≤ 1/50) :
    ∃ b c : ι × Index, edge θ (Kernel.lift M x b - Kernel.lift M x a) ∧
      edge θ (Kernel.lift M x c - Kernel.lift M x a) ∧
      edge θ (Kernel.lift M x c - Kernel.lift M x b) ∧
      Triangle (Kernel.lift M x b-Kernel.lift M x a) (Kernel.lift M x c-Kernel.lift M x a)
        (z-Kernel.lift M x a) := by
  obtain ⟨f,h,_,p,q,v⟩ := g
  simp only [one_pow,mul_one] at p q
  let y := Kernel.lift M x a
  obtain ⟨i,o,d⟩ := sector (fun j => f j-y) v (z-y)
  have e (j : Fin 6) : ‖z-y‖ ≤ ‖z-y-(f j-y)‖ := by
    obtain ⟨b,m⟩ := (h j).1
    rw [sub_sub_sub_cancel_right,←m,←dist_eq_norm,←dist_eq_norm]
    exact near b
  obtain ⟨b,u⟩ := (h i).1
  obtain ⟨c,w⟩ := (h (i+1)).1
  refine ⟨b,c,?_⟩
  rw [u,w]
  exact ⟨p i,p _,q i,in_triangle _ _ _ (v i) o d s (p _) (p _)
    (by rw [sub_sub_sub_cancel_right];exact q i) (e _) (e _)⟩


/-- The occupied union contains each triangle of short mutual bonds
between three vertices that pass the star test. -/
def Filled (M θ : ℝ) (x : ι → Plane) (F : Finset ι) (tiles : Set Plane) :=
  ∀ a b c : ι × Index,
    a.1 ∉ F → b.1 ∉ F → c.1 ∉ F →
    edge θ (Kernel.lift M x b-Kernel.lift M x a) →
    edge θ (Kernel.lift M x c-Kernel.lift M x a) →
    edge θ (Kernel.lift M x c-Kernel.lift M x b) →
    ∀ z ∈ cell0 M,
      Triangle (Kernel.lift M x b-Kernel.lift M x a) (Kernel.lift M x c-Kernel.lift M x a)
        (z-Kernel.lift M x a) → z ∈ tiles

theorem coverage [Fintype ι] (a : 0 < r) (s : θ ≤ 1/50) (d : R+2 ≤ U)
    (sp : Kernel.Separated (Kernel.lift M x) r) {tiles : Set Plane}
    (full : Filled M θ x (failed p M θ x) tiles) :
    Kernel.CoversNear M R U x (failed p M θ x) tiles := by
  intro z hz notin i close
  by_contra miss
  have good (j : ι × Index) (h : dist z (Kernel.lift M x j) ≤ U) :
      j.1 ∉ failed p M θ x := fun m => miss ⟨_,m,j.2,h⟩
  obtain ⟨k,n⟩ := nearest sp a z i
  have e : dist z (Kernel.lift M x k) ≤ R := by
    rw [dist_comm] at close
    exact (n i).trans close.le
  have g := good k (by linarith)
  have t : test p M x k.1 θ :=
    by_contra fun ne => g (mem_filter.mpr ⟨mem_univ _,ne⟩)
  obtain ⟨b,c,v,w,l,f⟩ := fan (lifted_test t) n s
  have m (y : ι × Index) (u : edge θ (Kernel.lift M x y-Kernel.lift M x k)) :
      y.1 ∉ failed p M θ x := by
    apply good
    have t := edge_short s u
    rw [←dist_eq_norm] at t
    linarith [dist_triangle_right z (Kernel.lift M x y) (Kernel.lift M x k)]
  exact notin (full k b c g (m b v) (m c w) v w l z hz f)


theorem triangle_closed (v w : Plane) : IsClosed {z | Triangle v w z} := by
  let K := Set.Icc ((0,0) : ℝ × ℝ) (1,1) ∩ {u | u.1+u.2 ≤ 1}
  let f (u : ℝ × ℝ) := u.1 • v + u.2 • w
  have t : {z | Triangle v w z} = f '' K := by
    ext z
    constructor
    · rintro ⟨A,B,a,b,c,rfl⟩
      exact ⟨(A,B),⟨⟨⟨a,b⟩,⟨by change A ≤ 1;linarith,by change B ≤ 1;linarith⟩⟩,c⟩,rfl⟩
    · rintro ⟨⟨A,B⟩,⟨⟨⟨a,b⟩,_⟩,c⟩,rfl⟩
      exact ⟨A,B,a,b,c,rfl⟩
  rw [t]
  have k : IsCompact K := isCompact_Icc.inter_right (isClosed_le
    (continuous_fst.add continuous_snd) continuous_const)
  exact (k.image (show Continuous f by unfold f; fun_prop)).isClosed

abbrev Corners (ι : Type) := (ι × Index) × (ι × Index) × (ι × Index)

def presentFace (M θ : ℝ) (x : ι → Plane) (F : Finset ι) (q : Corners ι) :=
  q.1.1 ∉ F ∧ q.2.1.1 ∉ F ∧ q.2.2.1 ∉ F ∧
    edge θ (Kernel.lift M x q.2.1-Kernel.lift M x q.1) ∧
    edge θ (Kernel.lift M x q.2.2-Kernel.lift M x q.1) ∧
    edge θ (Kernel.lift M x q.2.2-Kernel.lift M x q.2.1)

def tile (M : ℝ) (x : ι → Plane) (q : Corners ι) :=
  {z | Triangle (Kernel.lift M x q.2.1-Kernel.lift M x q.1)
    (Kernel.lift M x q.2.2-Kernel.lift M x q.1) (z-Kernel.lift M x q.1)}

def occupied (M θ : ℝ) (x : ι → Plane) (F : Finset ι) :=
  ⋃ q : {q // presentFace M θ x F q}, tile M x q.val

theorem occupied_filled (M θ : ℝ) (x : ι → Plane) (F : Finset ι) :
    Filled M θ x F (occupied M θ x F) := by
  intro a b c ha hb hc u v w z _ hz
  exact Set.mem_iUnion.mpr ⟨⟨(a,b,c),ha,hb,hc,u,v,w⟩,hz⟩

theorem occupied_measurable [Fintype ι] (M θ : ℝ) (x : ι → Plane) (F : Finset ι) :
    MeasurableSet (occupied M θ x F) := by
  apply MeasurableSet.iUnion
  intro q
  exact ((triangle_closed _ _).preimage
    (continuous_id'.sub (continuous_const (y:=Kernel.lift M x q.val.1)))).measurableSet

end SunHu.Defect.Hex

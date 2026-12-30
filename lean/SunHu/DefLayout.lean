import SunHu.DefHex

/-! Layout on a genuine period from the failed stars and dyadic
selection sets. Constructions are made in lattice-spacing units. -/
open LJ Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Defect

theorem bits_tight {M : ℝ} (p : 1 ≤ M) : (2:ℝ)^bits M < 2*M := by
  have a := zero_lt_one.trans_le p
  have t : 0 < log 2 := log_pos (by norm_num)
  have k := Nat.ceil_lt_add_one (div_nonneg (log_nonneg p) t.le)
  have b := mul_lt_mul_of_pos_right k t
  rw [add_mul,div_mul_cancel₀ _ t.ne'] at b
  rw [←log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) a.ne',
    log_pow,bits]
  linarith

theorem Lattice.diameter {M : ℝ} {Γ : AddSubgroup Plane} (T : Lattice Γ M)
    (x y : Plane ⧸ Γ) : dist x y ≤ M := by
  obtain ⟨z,e⟩ : ∃ z : Plane, (z : Plane ⧸ Γ) = x-y := Quot.exists_rep (x-y)
  obtain ⟨⟨a,b⟩,rfl⟩ := T.onto z
  let f := fun u : ℝ => u - M*round (u/M)
  have p := T.mp
  have t (u : ℝ) : |f u| ≤ M/2 := by
    have a := mul_le_mul_of_nonneg_left (abs_sub_round (u/M)) p.le
    rw [←abs_of_pos p,←abs_mul] at a
    rw [abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne',mul_one_div] at a
    exact a
  have h : (T.map (f a,f b) : Plane ⧸ Γ) = x-y := by
    rw [←e,eq_comm,QuotientAddGroup.eq_iff_sub_mem,T.period]
    refine ⟨round (a/M),round (b/M),?_⟩
    rw [←map_sub]
    apply congrArg T.map
    ext <;> simp [f]
  rw [dist_eq_norm,←h]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  apply (T.upper _).trans
  rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [max_le (t a) (t b)]

/-- The metric buffer width can be held fixed while the smallest
annulus grows. Both packing constants are independent of j and β. -/
structure Plan (g : Geometry) where
  r : ℝ
  buffer : ℝ
  Z : ℕ
  rp : 0 < r
  small : r ≤ 1
  bp : 0 ≤ buffer
  grid : ((2*(1+g.d+2)+1/8)/(1/8))^2 ≤ Z
  neighbourhood : ((2*buffer+r)/r)^2 ≤ Z

variable {g : Geometry} {β : ℝ} {j : ℕ} {p : Plan g} {Γ : AddSubgroup Plane}
    [IsClosed (Γ : Set Plane)]

structure Pattern (p : Plan g) (β : ℝ) (j : ℕ) (Γ : AddSubgroup Plane)
    [IsClosed (Γ : Set Plane)] where
  torus : Lattice Γ (g.M β j)
  marks : Marks (Plane ⧸ Γ)
  particles : Finset (Plane ⧸ Γ)
  support : marks.failures ⊆ particles
  roots : ∀ x ∈ marks.selected, x.2 ∈ particles
  sep : Nets.Sparse particles p.r
  present : (marks.active β g.B j).Nonempty
  large : 1 ≤ β
  room : p.buffer ≤ g.R β 0

namespace Pattern
variable (u : Pattern p β j Γ)
def K := u.particles.filter fun y =>
  (∃ x ∈ u.marks.failures, dist y x ≤ p.buffer) ∨ ∃ a ∈ u.marks.selected, a.2 = y

theorem K_nonempty : u.K.Nonempty := by
  obtain ⟨x,h⟩ := u.present
  refine ⟨x,mem_filter.mpr ?_⟩
  rcases u.marks.in_active.mp h with a|⟨b,k,_,rfl⟩
  · exact ⟨u.support a,Or.inl ⟨x,a,by rw [dist_self]; exact p.bp⟩⟩
  · exact ⟨u.roots _ k,Or.inr ⟨b,k,rfl⟩⟩

include u in
theorem length : 1 < g.M β j := by
  unfold Geometry.M
  linarith [g.R_big u.large j]

def layout : Layout g β j p.Z where
  α := Plane ⧸ Γ
  κ := Lattice.Cells (bits (g.M β j))
  marks := u.marks
  live := u.present
  fixed := u.K
  buffer := g.fixed_from_buffer (quotient_planar Γ) u.marks u.K p.rp p.bp u.room
    (fun _ h _ t => u.sep _ (mem_filter.mp h).1 _ (mem_filter.mp t).1)
    (fun _ h => (mem_filter.mp h).2) p.neighbourhood
  cell := u.torus.cells (bits (g.M β j))
  grid := u.torus.grid (bits_tight u.length.le).le (bits_big u.torus.mp) _ _ p.grid
  depth := bits (g.M β j)
  size := (bits_tight u.length.le).le.trans (by unfold Geometry.M; linarith)

def free := u.particles \ u.K
def nearest (x : Plane ⧸ Γ) := (exists_min_image u.K (dist x) u.K_nonempty).choose
def depth (x : Plane ⧸ Γ) := dist x (u.nearest x)
def Jstar := (u.K.card:ℝ) + ∑ x ∈ u.free, 1/(1+u.depth x)^2

theorem depth_le {C : ℝ} (c : ((2*(2+2)+p.r)/p.r)^2 ≤ C) :
    u.Jstar ≤ C*(u.layout.k+u.layout.cells) := by
  have f : Nets.Sparse u.free p.r :=
    fun _ a _ b => u.sep _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1
  have a := u.torus.cell_close (bits_tight u.length.le).le (bits_big u.torus.mp)
  have b := depth_bound (quotient_planar Γ) u.K u.free u.layout.cell
    u.layout.depth p.rp (by norm_num : (0:ℝ) ≤ 2) f (fun _ => u.torus.center)
    (fun e x => by rw [dist_comm];exact a e x)
    u.depth (fun _ _ => dist_nonneg)
    (fun x _ => ⟨u.nearest x,(exists_min_image u.K (dist x) u.K_nonempty).choose_spec.1,le_rfl⟩)
    (fun x _ => by
      change 1+dist x (u.nearest x) < (2:ℝ)^(bits (g.M β j)+1)
      rw [pow_succ]
      linarith [u.length,u.torus.diameter x (u.nearest x),bits_big u.torus.mp])
  have l : 1 ≤ C := by
    refine le_trans ?_ c
    exact one_le_pow₀ ((one_le_div p.rp).mpr (by linarith))
  have d := le_mul_of_one_le_left u.layout.nn.1 l
  have e := mul_le_mul_of_nonneg_right c u.layout.nn.2.1
  change _ ≤ ((2*(2+2)+p.r)/p.r)^2 * u.layout.cells at b
  change u.layout.k + _ ≤ _
  linarith

end Pattern
end SunHu.Defect

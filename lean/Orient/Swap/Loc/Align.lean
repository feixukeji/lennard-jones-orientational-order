import Orient.Swap.Loc.Symmetry
import Orient.Swap.Loc.Recognition

/-! Propagation from an arbitrary first spoke to every vertex read by a
wall. This also handles charts rooted on a different period lift. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {p : Period} {X : Cloud} {v : Lattice} {F G : Patch}
  {s k : ℕ} {x : Plane} {l m : ℝ} {V : Finset Lattice}

lemma hex_spokes (s : ℕ) (h : ∀ w ∈ Concrete.ball s, F w = G w →
    ∀ i, F (w+eu i) = G (w+eu i) → ∀ j, F (w+eu j) = G (w+eu j))
    (e : F 0 = G 0) {i : Fin 6} (first : F (eu i) = G (eu i)) :
    ∀ w, hex w ≤ s → F w = G w := by
  let P := fun w => F w = G w ∧ ∀ j, F (w+eu j) = G (w+eu j)
  have all : ∀ w, hex w ≤ s → P w := by
    refine hex_connected P ⟨e,h 0 (ball_mem.mpr (by simp [hex,rad])) e i (by simpa)⟩ ?_
    intro w _ j hw a
    have rev : w+eu j+eu (j+3) = w := by fin_cases j <;> simp [eu,Prod.ext_iff]
    exact ⟨a.2 j,h _ (ball_mem.mpr hw) (a.2 j) (j+3) (by rw [rev,a.1])⟩
  exact fun w hw => (all w hw).1

def RefillStars (a : Params) (l : ℝ) (V : Finset Lattice) (F : Patch) (S : Set Plane) :=
  (∀ w ∈ extend V, F w ∈ S) ∧
  ∀ w ∈ V, Concrete.star S l (a.τ/10) (a.τ/8) 1.3 (F w) (fun i => F (w+eu i)) ≠ 0

lemma aligned_step (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hl : l ∈ Ioc (0:ℝ) (K₀ a)) (h : RefillStars a l V F (support p X))
    (inc : ∀ u, hex u ≤ 4*s → v+u ∈ V) (i : Fin 6) (d : Lattice) :
    FacesGood (wider a) (K₀ a) (Concrete.ball (4*s)) (aligned F v i (p.shift d)) ∧
      ∀ u ∈ extend (Concrete.ball (4*s)), aligned F v i (p.shift d) u ∈ support p X := by
  have mem (w) (hw : w ∈ Concrete.ball (4*s)) : v+turn i false w ∈ V :=
    inc _ (by rw [turn_hex]; exact ball_mem.mp hw)
  have e (w) (j : Fin 6) : v+turn i false (w+eu j) = v+turn i false w + eu (i+j) := by
    rw [turn_add,turn_unit,add_assoc]
  constructor
  · intro w hw j
    simp only [aligned,e,add_sub_add_right_eq_sub,← add_assoc i]
    exact star_step sc ht hl (by linarith) (by linarith) (h.2 _ (mem w hw)) (i+j)
  intro u hu
  refine support_shift (h.1 _ ?_) d
  rcases Finset.mem_union.mp hu with g|g
  · exact Finset.mem_union_left _ (mem _ g)
  obtain ⟨⟨w,j⟩,hw,rfl⟩ := Finset.mem_image.mp g
  dsimp only
  rw [e]
  exact spoke_mem (mem _ (Finset.mem_product.mp hw).1) _

lemma chart_step (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hm : m ∈ Ioc (0:ℝ) (K₀ a))
    (g : G ∈ placements (support p X) x s) (b : 0 < factor (support p X) m a.τ s G) :
    FacesGood (wider a) (K₀ a) (Concrete.ball (4*s)) G ∧
      ∀ u ∈ extend (Concrete.ball (4*s)), G u ∈ support p X := by
  constructor
  · exact fun w hw i => star_step sc ht hm (by linarith) le_rfl
      (Finset.prod_ne_zero_iff.mp b.ne' _ hw) i
  intro u hu
  apply g.2.2.1
  apply ball_mem.mpr
  rcases Finset.mem_union.mp hu with h|h
  · exact (ball_mem.mp h).trans (Nat.le_succ _)
  obtain ⟨⟨w,i⟩,hw,rfl⟩ := Finset.mem_image.mp h
  exact hex_edge (ball_mem.mp (Finset.mem_product.mp hw).1) i

theorem match_chart (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hl : l ∈ Ioc (0:ℝ) (K₀ a)) (hm : m ∈ Ioc (0:ℝ) (K₀ a))
    (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (h : RefillStars a l V F (support p X))
    (inc : ∀ u, hex u ≤ 4*s → v+u ∈ V) (d : Lattice) (hd : F v+p.shift d = x)
    (g : G ∈ placements (support p X) x s) (b : 0 < factor (support p X) m a.τ s G) :
    ∃ i, ∀ w, hex w ≤ 4*s → G w = aligned F v i (p.shift d) w := by
  have hv : v ∈ V := by simpa using inc 0 (by simp [hex,rad])
  have h0 : (0:Lattice) ∈ Concrete.ball (4*s) := ball_mem.mpr (by simp [hex,rad])
  obtain ⟨pg,mg⟩ := chart_step sc ht hm g b
  have base : F v+p.shift d = G 0 := hd.trans g.1.symm
  obtain ⟨i,j,e⟩ := common_spoke sc ht hl.1 hm.1
    (fun i => h.1 _ (spoke_mem hv i)) (fun j => mg _ (spoke_mem h0 j))
    (h.2 _ hv) (Finset.prod_ne_zero_iff.mp b.ne' 0 h0) d base
  obtain ⟨pf,mf⟩ := aligned_step sc ht hl h inc (i-j) d
  have hk := zero_lt_one.trans_le (K_large a)
  refine ⟨i-j,hex_spokes (4*s) (fun w hw root k edge => spokes_eq sc (by
    change 0 < 2*a.τ; positivity) ⟨hk,le_rfl⟩ pg pf
      (fun u hu => support_distance sep hL (mg u hu) (mf u hu)) hw root edge)
    ?_ (i := j) ?_⟩
  · simpa [aligned,turn] using base.symm
  simpa [aligned,turn_unit] using e.symm

theorem selected_lengths (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hl : l ∈ Ioc (0:ℝ) (K₀ a)) (hm : m ∈ Ioc (0:ℝ) (K₀ a))
    (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (h : RefillStars a l V F (support p X))
    (inc : ∀ u, hex u ≤ 4*2^k → v+u ∈ V) (d : Lattice) (hd : F v+p.shift d = x) :
    ∀ y ∈ lengths (chart (support p X) m a.τ x (2^k)) 0 k, y = 0 ∨ y ∈ lengths F v k := by
  unfold chart
  dsimp only
  split
  next h' =>
    obtain ⟨i,eq⟩ := match_chart sc ht hl hm sep hL h inc d hd h'.choose_spec.1 h'.choose_spec.2.1
    exact fun y hy => Or.inr (aligned_lengths eq y hy)
  intro y hy
  obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hy
  left
  rw [test_constant ht' (by positivity) (by intro _ _; rfl)]
  simp [frob]

end Orient.Swap

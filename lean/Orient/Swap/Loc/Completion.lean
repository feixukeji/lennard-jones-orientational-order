import Orient.Swap.Loc.Interior
import Orient.Swap.Loc.Mesh

/-! All qualitative tests of a filled disc with a prescribed collar. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

def pad (R : ℕ) (Y : Patch) : Patch :=
  fun v => if v ∈ extend (patch R false) then Y v else 0

lemma pad_eq {R : ℕ} {Y : Patch} {v : Lattice} (hv : v ∈ patch R false) :
    pad R Y v = Y v := ite_eq_left (Finset.mem_union_left _ hv)

lemma pad_spoke {R : ℕ} {Y : Patch} {v : Lattice} (hv : v ∈ patch R false) (i : Fin 6) :
    pad R Y (v+eu i) = Y (v+eu i) := ite_eq_left (spoke_mem hv i)

namespace Source
variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {A B : Cloud}
  {F Y : Patch} {v : Lattice} (h : Source a j l p ν B F)
  (pert : Perturbed a j l p ν F Y) (ins : Interior (a.R j) p ν.1 Y A)
include h pert ins

lemma pad_labels (hv : v ∈ extend (patch (a.R j) false)) :
    ∃ x ∈ ν.2.1 ∪ A, liftAt p ν.1 x.1 = pad (a.R j) Y v ∧
      (x ∈ A ↔ rad v < 5*a.R j) ∧ (v ∈ patch (a.R j) false → ∀ k ∈ x.2, a.topBit j < k) := by
  rw [pad,ite_eq_left hv]
  by_cases b : rad v < 5*a.R j
  · obtain ⟨x,hx,e⟩ := ins.each _ b
    refine ⟨x,Finset.mem_union_right _ hx,e.symm,iff_of_true hx b,?_⟩
    simp [(ins.all _ hx).2.1]
  have r := h.size.big
  have bound := ext_new hv
  have m : v ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  obtain ⟨x,hx,e,mem,off⟩ := h.good.2.2.2.2.2.2.1 v (in_extended m)
  have g := (Finset.mem_union.mp hx).resolve_right (fun u => b (mem.mp u))
  exact ⟨x,Finset.mem_union_left _ g,e.trans (pert.1 _ (not_lt.mp b)).symm,
    iff_of_false (Finset.disjoint_left.mp (h.disjoint pert ins) g) b,fun _ => off m⟩

lemma pad_star (hv : v ∈ patch (a.R j) false) :
    let Z := pad (a.R j) Y
    Concrete.star (support p (ν.2.1 ∪ A)) (l j) (a.τ/10) (a.τ/8) 1.3 (Z v)
      (fun i => Z (v+eu i)) = 1 := by
  intro Z
  have b := refill_patch.mp hv
  have r := h.size.big
  have ht := h.size.τ.τ
  have p' := h.size.pos
  have eq : (fun i => Z (v+eu i)) = fun i => Y (v+eu i) := funext (pad_spoke hv)
  rw [eq,show Z v = Y v from pad_eq hv]
  refine star_perfect (θ := angle (a.R j) p ν) p' p' ht (by
    rw [sub_self,abs_zero]; have := ht.1; positivity)
    (fun i => h.field_edge pert (by omega) i (by have := spoke_rad v i; omega))
      ?_ le_rfl (by linarith [ht.1])
  intro x hx ne out
  exact le_of_not_gt fun bad => out ((h.nearby pert ins hv hx bad).resolve_left ne)

lemma pad_embedded :
    embedded (patch (a.R j) false) (pad (a.R j) Y) (support p (ν.2.1 ∪ A)) := by
  have r := h.size.big
  have lp := h.size.pos
  refine mesh_embedded lp ?_ ?_ ?_
  · intro v hv
    obtain ⟨x,hx,e,_⟩ := h.pad_labels pert ins (Finset.mem_union_left _ hv)
    rw [← e]
    refine in_support hx ?_ _
    rcases Finset.mem_union.mp hx with h'|h'
    · exact (h.good.2.2.2.2.1 _ h').1
    exact (ins.all _ h').1
  · intro v hv i hw
    rw [pad_eq hw,pad_eq hv]
    have b := refill_patch.mp hv
    have c := refill_patch.mp hw
    exact (h.edge_length pert (by omega) i (by omega)).2
  intro v hv x hx ne
  rw [pad_eq hv] at ne ⊢
  by_contra! bad
  obtain ⟨i,rfl⟩ := (h.nearby pert ins hv hx (by linarith)).resolve_left ne
  have b := refill_patch.mp hv
  exact bad.not_ge (h.edge_length pert (by omega) i (by have := spoke_rad v i; omega)).1

theorem pad_completion : pad (a.R j) Y ∈ completions a j p ν A false := by
  have r := h.size.big
  have fixed (w : Lattice) (hw : w ∈ band a j) : pad (a.R j) Y w = F w :=
    (pad_eq (refill_patch.mpr hw.2)).trans (pert.1 _ hw.1)
  refine ⟨h.sep_new pert ins,h.disjoint pert ins,h.good.2.2.1,fun _ hx =>
    h.interior_poly pert ins hx,h.good.2.2.2.2.1,
    fun w hw => (fixed w hw).trans (h.good.2.2.2.2.2.1 w hw),fun _ hv =>
    h.pad_labels pert ins hv,?_,fun _ hv => ite_eq_right hv,?_,h.pad_embedded pert ins,?_⟩
  · intro _ x hx
    obtain ⟨_,_,w,b,e⟩ := ins.all _ hx
    have m : w ∈ patch (a.R j) false := refill_patch.mpr (by omega)
    exact ⟨w,m,(pad_eq m).trans e⟩
  · intro v hv w hw e
    rw [pad,ite_eq_left (Finset.mem_coe.mp hv),pad,ite_eq_left (Finset.mem_coe.mp hw)] at e
    exact h.field_inj pert hv hw e
  have same (w) (hw : w ∈ Concrete.boundary (5*a.R j)) : pad (a.R j) Y w = F w :=
    fixed _ ⟨(boundary_iff.mp hw).ge,by rw [boundary_iff.mp hw]; omega⟩
  refine lt_of_lt_of_eq h.good.2.2.2.2.2.2.2.2.2.2.2 (Finset.sum_congr rfl fun w hw => ?_)
  rw [same w hw,same _ (next_step (by omega) hw).1]

lemma disc_witness :
    ∃ Z ∈ completions a j p ν A false,
      (∀ w ∈ patch (a.R j) false, Concrete.star (support p (ν.2.1 ∪ A)) (l j)
        (a.τ/10) (a.τ/8) 1.3 (Z w) (fun i => Z (w+eu i)) = 1) ∧
      ∀ w, rad w ≤ 5*a.R j+a.R j/2 →
        ‖Z w - fillPatch (a.R j) (motion (a.R j) (l j) p ν) F w‖ ≤ 1/(a.R j:ℝ)^2 := by
  refine ⟨_,h.pad_completion pert ins,fun _ hw => h.pad_star pert ins hw,fun w hw => ?_⟩
  rw [pad_eq (refill_patch.mpr hw)]
  exact pert.2 w

end Source
end Orient.Swap

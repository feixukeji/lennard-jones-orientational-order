import Order.IndexWalls
import Order.WallIndex

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {s : G.Sites} {N : ℕ}

def wallPatch (i : Fin b.free) : Patch := fun v => p.wrap (y i) + offset G.frame (G.root i) v

lemma offset_step (chart : G.chartAt s N) {v : Lattice}
    (hv : hex v ≤ N) (k : Fin 6) (hv' : hex (v+eu k) ≤ N) :
    offset G.frame s (v+eu k) - offset G.frame s v =
      G.fans.step (adjust G.ext.layout k (move G.frame v s)) := by
  obtain ⟨next,step⟩ := chart.1 v (v+eu k) hv hv'
  rw [add_sub_cancel_left,stride_single] at next
  rw [add_sub_cancel_left] at step
  have len : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k,rfl⟩
  have dir : pathDir (eu k) 0 = k := by
    apply Rec.Fibre.eu_inj
    simpa only [len,pointAt,sum_range_one] using finish (eu k)
  let e := adjust G.ext.layout k (move G.frame v s)
  have live : ∃ a, G.fans.Opposite e a := by
    by_contra miss
    have stay : (move G.frame (v+eu k) s).1 = (move G.frame v s).1 := by
      rw [← next]
      change (G.fans.back e).1 = e.1
      rw [Fans.back,dite_eq_right miss]
    have eq : v+eu k = v := chart.2 (Rec.Fibre.in_ball.mpr hv') (Rec.Fibre.in_ball.mpr hv) stay
    have zero : eu k = 0 := add_left_cancel (eq.trans (add_zero v).symm)
    rw [zero] at len
    exact Nat.zero_ne_one len
  obtain ⟨a,opp⟩ := live
  rw [← step,offset,len,sum_range_one,dir]
  change vector G.fans e = G.fans.step e
  rw [vector,G.fans.back_eq G.frame.labels opp,ite_eq_left opp]

lemma wall_wrap (i : Fin b.free) (v : Lattice) :
    p.wrap (G.wallPatch i v) =
      p.wrap (G.ext.layout.lift (move G.frame v (G.root i)).1) := by
  have step (e : G.Sites) (z : Plane) (hz : p.wrap z = p.wrap (G.ext.layout.lift e.1)) :
      p.wrap (z + vector G.fans e) = p.wrap (G.ext.layout.lift (G.fans.back e).1) := by
    by_cases live : ∃ a, G.fans.Opposite e a
    · obtain ⟨a,opp⟩ := live
      obtain ⟨w,hw⟩ := opp.2
      obtain ⟨t,ht⟩ := (p.wrap_spec z).2
      rw [vector,G.fans.back_eq G.frame.labels opp,ite_eq_left opp,ht,hz,add_right_comm,
        wrap_add,Fans.step,add_sub_cancel,hw,wrap_add,p.wrap_of_mem (p.wrap_spec _).1]
    have miss : ¬ G.fans.Opposite e (G.fans.back e) := fun h => live ⟨_,h⟩
    rw [vector,ite_eq_right miss,add_zero,Fans.back,dite_eq_right live]
    exact hz
  let e (j : ℕ) := adjust G.ext.layout (pathDir v j) (steps G.frame v j (G.root i))
  have walk (j : ℕ) :
      p.wrap (p.wrap (y i) + ∑ k ∈ range j, vector G.fans (e k)) =
        p.wrap (G.ext.layout.lift (steps G.frame v j (G.root i)).1) := by
    induction j with
    | zero =>
      rw [sum_range_zero,add_zero,p.wrap_of_mem (p.wrap_spec _).1]
      change p.wrap (y i) = p.wrap (G.ext.layout.lift (G.ext.map i))
      rw [G.ext.positions]
    | succ j ih =>
      rw [sum_range_succ,← add_assoc]
      exact step (e j) _ ih
  exact walk (hex v)

end Orient.Vib.Pinned.Net

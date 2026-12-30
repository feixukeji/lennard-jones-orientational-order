import Order.PhysicalPressure
import Orient.Vib.Gra.Hat

/-! The averaging radius varies by at most one across an edge. Distances
to the original pins are measured in lattice units, including on the
enlarged set of complete stars. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def depth (p : Period) (K : Finset Plane) (l : ℝ) (x : Plane) :=
  (⨅ z : K, sepDist p x z.val) / l

def scale (d : ℝ) := ⌊d/1024⌋₊ + 1

namespace Net

def level (i : Fin G.ext.layout.free) :=
  scale (depth p b.K l (G.ext.layout.lift i))

def width (s : G.Sites) := G.level s.1

lemma width_pos (s : G.Sites) : 1 ≤ G.width s := Nat.succ_pos _

def costAt (s : G.Sites) := (G.fans s.1).tolerance^2

def nearby (s : G.Sites) :=
  ∑ v ∈ ball (12*G.width s), G.costAt (move G.frame v s)

lemma cost_nn (s : G.Sites) : 0 ≤ G.costAt s := sq_nonneg _
lemma nearby_nn (s : G.Sites) : 0 ≤ G.nearby s := sum_nonneg fun _ _ => G.cost_nn _

lemma width_deep (hl : 0 < l) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (s : G.Sites) (h : 2 ≤ G.width s) :
    s.1 ∉ shallow p G.ext.layout G.ext.layout.lift (5*(64*G.width s)*l) := by
  intro near
  obtain ⟨z,hz,dist⟩ := (mem_filter.mp near).2
  let i : ↥b.K := ⟨z,G.fixed_subset fixed hz⟩
  let : Nonempty ↥b.K := ⟨i⟩
  let x := G.ext.layout.lift s.1
  have u : depth p b.K l x ≤ sepDist p x z/l :=
    div_le_div_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) i) hl.le
  have nn : 0 ≤ depth p b.K l x :=
    div_nonneg (Real.iInf_nonneg (fun _ => p.sep_nonneg _ _)) hl.le
  have e : (G.width s:ℝ) ≤ depth p b.K l x / 1024 + 1 := by
    unfold width level scale
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity : 0 ≤ depth p b.K l x/1024)) le_rfl
  have bound : 2 ≤ (G.width s:ℝ) := by exact_mod_cast h
  have low : 5*(64*G.width s:ℝ) ≤ sepDist p x z/l := by linarith only [u,e,bound]
  exact dist.not_ge ((le_div_iff₀ hl).mp low)

lemma width_flat (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (s : G.Sites)
    (h : 2 ≤ G.width s) :
    ∃ c : AtRoot p G.ext.layout G.ext.layout.lift l (64*G.width s) s.1,
      Nonempty (DiscFrame c G.fans) := by
  have deep := G.width_deep hl fixed s h
  have hu : 10 ≤ 64*(G.width s:ℝ) := by
    linarith only [show (2:ℝ) ≤ G.width s by exact_mod_cast h]
  have good (i) : Good l q (lifted G.ext.layout p G.ext.layout.lift)
      (p.wrap (G.ext.layout.lift i)) := by
    rw [lifted,G.ext.same]
    exact G.ext.good i
  obtain ⟨c⟩ := free_atlas tc hl G.ext.fixed good _ _ hu deep
  exact ⟨c,disc_frame hl hu c G.ext.fixed deep G.fans G.frame.labels (fun i => (G.tol i).trans hq)⟩

end Net
end Orient.Vib.Pinned

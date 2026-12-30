import Order.VolumeRetained
import Order.VolumeProduct
import Order.VolumeEnergy
import Order.VolumeRates

/-! Compare the two factorisations on a fixed face. Both coefficients
vanish together, or their positive common value determines a single
retained set to which the energy comparison applies. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Side
open Concrete Swap.Jet Thin Flow Aligned

variable {r : Run} {j k : ℕ} {d : Disc} {u : Plane} {t B sign s : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Op k} {i : Flow.Index} {b : Bool}
  {v : Sample (r.a.topBit j+1)} {I F : Finset (Fin k)} {l : List (Op k)}

abbrev ident := IsometryEquiv.refl Plane

def piece (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane) (b : Bool)
    (u : Plane) (x : Args k) (σ : Fin k → Bits) (i : Flow.Index)
    (v : Sample (r.a.topBit j+1)) (I F : Finset (Fin k)) (l : List (Op k)) :=
  mixed l (cutTerm r j p t (e ∘ x) σ (projectIndex r j p e b i)
    (p.wrap (e u),Samples.project p e v) I F) (e ∘ x) Finset.univ

lemma gap_nn (ctl : control r j d (r.flow j t) B) (ok : admissible r j d x σ o)
    (hs : |sign| = 1) : 0 ≤ jumpGap r j d t B sign x σ o :=
  sub_nonneg.mpr ((sign_le hs).trans (ctl k x σ o ok))

lemma charge_nn (bn : 0 ≤ B) (gap : 0 ≤ jumpGap r j d t B sign x σ o) (u : Plane) :
    0 ≤ compareCharge r j d t B sign x σ o u := by
  refine add_nonneg gap (mul_nonneg (by positivity) ?_)
  have := Volume.Source.weight_nn d u
  have := Volume.Source.weight_nn d (x o.1)
  unfold cost
  split <;> positivity

set_option maxHeartbeats 950000 in
lemma two_pieces (rates : matchingRates r j) (energy : volumeEnergy r j)
    (hp : r.a.radius j ≤ d.p.L) (hq : r.a.radius j ≤ d.q.L) (he : handed d.e b)
    (η : 0 < r.a.η) (rn : 1 ≤ (r.a.R j:ℝ)) (vn : 1 ≤ r.B₀ j)
    (left : decomposes r j d.p t) (right : decomposes r j d.q t)
    (ht : t ∈ Icc (0:ℝ) 1) (bn : 0 ≤ B) (ctl : control r j d (r.flow j t) B)
    (ok : admissible r j d x σ o) (hu : u ∈ common r.a j d) (hs : |sign| = 1)
    (m : fits r j (full σ x) i)
    (ha : ∀ a ∈ cloud v, a.1 ∈ Metric.closedBall u (nearRadius r.a j))
    (hI : Finset.univ \ I ⊆ deletions [o]) (hF : F ⊆ deletions [o])
    (far : ∀ n ∈ F, nearRadius r.a j < ‖x n-u‖)
    (word : l = [o] ∨ l = [] ∧ ‖x o.1-u‖ ≤ nearRadius r.a j)
    (sg : |s| = 1) (same : l = [o] → s = sign ∧ I = Finset.univ ∧ (o.2 = none → o.1 ∈ F)) :
    s * (piece r j d.p t ident false u x σ i v I F l -
      piece r j d.q t d.e b u x σ i v I F l) ≤
      32 * (Flow.factor r.a)^6 *
        (amountAt r j d.p t ident false u x σ o i v + amountAt r j d.q t d.e b u x σ o i v) *
        compareCharge r j d t B sign x σ o u := by
  have gap := gap_nn ctl ok hs
  have nn := charge_nn bn gap u
  have lp : x ∈ SectorSpace.domain r d.p k := Gas.near_sep d.left ok.1 ok.2.1
  have rp : d.e ∘ x ∈ SectorSpace.domain r d.q k :=
    Gas.near_sep d.right (Compare.right_ball ok) (Compare.right_sep ok)
  have L := left _ (d.p.wrap_spec u).1 k x σ o lp ok.2.2.1 (movedIndex r j d.p id i)
    (Samples.project d.p ident v) I F hI hF
    (fun n h => (outer_iff d.left hu ok ident n).mpr (far n h))
  have R := right _ (d.q.wrap_spec (d.e u)).1 k (d.e ∘ x) σ o rp ok.2.2.1
    (projectIndex r j d.q d.e b i) (Samples.project d.q d.e v) I F hI hF
    (fun n h => (outer_iff (large_right d) hu ok d.e n).mpr (far n h))
  dsimp only at L R
  rw [show cloud (Samples.project d.p ident v) = Swap.End.down d.p (cloud v)
    from left_sample ..] at L
  rw [Samples.project_cloud] at R
  obtain ⟨eq,eq'⟩ := germ rates hp hq he η ok hu m ha I t
  unfold leftCoeff rightCoeff at eq eq'
  have len : l.length ≤ 1 := by rcases word with h|⟨h,_⟩ <;> simp [h]
  have wn : 0 ≤ 32 * (Flow.factor r.a)^6 *
      (amountAt r j d.p t ident false u x σ o i v + amountAt r j d.q t d.e b u x σ o i v) *
      compareCharge r j d t B sign x σ o u :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (amount_nn ..) (amount_nn ..))) nn
  rcases L with ⟨off,zero⟩|⟨J,del,reg,act,flat⟩
  · rcases R with ⟨_,zero'⟩|⟨_,_,_,a,_⟩
    · rw [show piece r j d.p t ident false u x σ i v I F l = 0 from zero l len,
        show piece r j d.q t d.e b u x σ i v I F l = 0 from zero' l len,sub_self,mul_zero]
      exact wn
    exact (a.1.ne' (eq.symm.trans off)).elim
  rcases R with ⟨off,_⟩|⟨K,del',reg',act',_⟩
  · exact (act.1.ne' (eq.trans off)).elim
  have idK := same_set η ok hu m reg.1 reg'.1 del del'
  subst K
  have change := Aligned.change ok hu ha (ActionMeasure.sample_colours v) reg
  have cost := energy d hp hq t ht B bn ctl k x σ o ok u hu I J F (cloud v) change
  unfold amountAt
  rw [show cloud (Samples.project d.p ident v) = Swap.End.down d.p (cloud v)
    from left_sample ..,Samples.project_cloud]
  exact branch_product rn vn bn sg (fun h => (same h).1) gap hu (ok.1 o.1) word
    act act' eq eq' (fun out => flat ((outer_iff d.left hu ok ident o.1).mpr out))
    ⟨cost.1,fun h => cost.2 (same h).2.1 (same h).2.2⟩

end Orient.Evo.Volume.Side

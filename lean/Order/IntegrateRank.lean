import Order.AverageCoeffs
import Order.LineIntegral
import Order.RankLine

/-! The rank integration in (A.1) is a linear operation on a
finite-dimensional polynomial space even for nonsmooth lists away
from the separated configurations under consideration. -/
noncomputable section
open LJ Finset
open MeasureTheory hiding average
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

def retain {ι : Type} (p : ι → ℝ) (u : ℝ) (i : ι) := u*p i

def rankedLaw {ι : Type} (I : Finset ι) (p : ι → ℝ) (F : FieldOn ι) :=
  ∫ u in Set.Icc (0:ℝ) 1, average I (retain p u) F

lemma integrate_rank {ι : Type} [DecidableEq ι] (I : Finset ι)
    (p : ℝ → ι → ℝ) (F : ℝ → FieldOn ι) (d e : ι → ℝ) (G H : FieldOn ι)
    (hp : ∀ i ∈ I, Line (fun t => p t i) (d i) (e i))
    (hf : ∀ S ⊆ I, Line (fun t => F t S) (G S) (H S)) :
    let A := fun u => coeffG I (F 0) G (retain (p 0) u) (retain d u)
    let B := fun u => coeffH I (F 0) G H (retain (p 0) u) (retain d u) (retain e u)
    IntegrableOn A (Set.Icc 0 1) ∧ IntegrableOn B (Set.Icc 0 1) ∧
    Line (fun t => rankedLaw I (p t) (F t))
      (∫ u in Set.Icc (0:ℝ) 1, A u) (∫ u in Set.Icc (0:ℝ) 1, B u) := by
  intro A B
  exact line_integral (fun t u => average I (retain (p t) u) (F t)) A B
    (rank_polynomial I p F) fun u =>
      line_average I (fun t => retain (p t) u) F (retain d u) (retain e u) G H
        (fun i m => (hp i m).scale u) hf

lemma integrate_change {ι : Type} [DecidableEq ι] (I : Finset ι)
    (p : Bool → ℝ → ι → ℝ) (F : ℝ → FieldOn ι) (d e : Bool → ι → ℝ) (G H : FieldOn ι)
    (hp : ∀ b, ∀ i ∈ I, Line (fun t => p b t i) (d b i) (e b i))
    (hf : ∀ S ⊆ I, Line (fun t => F t S) (G S) (H S))
    (L J : ℝ)
    (bound : ∀ u ∈ Set.Icc (0:ℝ) 1,
      let A := fun b => coeffG I (F 0) G (retain (p b 0) u) (retain (d b) u)
      let B := fun b => coeffH I (F 0) G H (retain (p b 0) u) (retain (d b) u) (retain (e b) u)
      |A false - A true| ≤ L ∧ |B false - B true| ≤ J) :
    ∃ l j, Line (fun t => rankedLaw I (p false t) (F t) - rankedLaw I (p true t) (F t)) l j ∧
      |l| ≤ L ∧ |j| ≤ J := by
  obtain ⟨a,b,h⟩ := integrate_rank I (p false) F (d false) (e false) G H (hp _) hf
  obtain ⟨c,f,k⟩ := integrate_rank I (p true) F (d true) (e true) G H (hp _) hf
  refine ⟨_,_,h.sub k,?_,?_⟩
  · rw [← integral_sub a c]
    exact avg_integral_bound fun u hu => (bound u hu).1
  rw [← integral_sub b f]
  exact avg_integral_bound fun u hu => (bound u hu).2

end Orient.Vib.Mod

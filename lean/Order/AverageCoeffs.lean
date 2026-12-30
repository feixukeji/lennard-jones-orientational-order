import Order.LineAverage

/-! The coefficient costs for changing the retention probabilities
between two scales. The rank is fixed in this calculation. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

abbrev FieldOn (ι : Type) := Finset ι → ℝ

def coeffG {ι : Type} [DecidableEq ι] (I : Finset ι)
    (F G : FieldOn ι) (p d : ι → ℝ) :=
  average I p G + ∑ i ∈ I, d i * average (I.erase i) p (delta F i)

def coeffH {ι : Type} [DecidableEq ι] (I : Finset ι)
    (F G H : FieldOn ι) (p d e : ι → ℝ) :=
  average I p H +
    (∑ i ∈ I, (e i * average (I.erase i) p (delta F i) +
      2*d i * average (I.erase i) p (delta G i))) +
    ∑ i ∈ I, ∑ j ∈ I.erase i, d i*d j *
      average ((I.erase i).erase j) p (delta (delta F i) j)

variable {ι : Type} [DecidableEq ι]

def Supported (I : Finset ι) (P : ι → Prop) (M : ℝ) (p d e : ι → ℝ) :=
  ∀ i ∈ I, p i ∈ Set.Icc (0:ℝ) 1 ∧ |d i| ≤ M ∧ |e i| ≤ M^2 ∧
    (¬ P i → d i = 0 ∧ e i = 0)

def Charges (I : Finset ι) (M : ℝ) (F G H : FieldOn ι) (R : ι → ℝ) :=
  ∀ i ∈ I, 0 ≤ R i ∧
    (∀ S ⊆ I.erase i, |delta F i S| ≤ R i ∧ |delta G i S| ≤ 8*M*R i ∧
      |delta H i S| ≤ 108*M^2*R i) ∧
    ∃ T : ι → ℝ, (∑ j ∈ I.erase i, T j) ≤ R i ∧
      ∀ j ∈ I.erase i, ∀ S ⊆ (I.erase i).erase j, |delta (delta F i) j S| ≤ T j

end Orient.Vib.Mod

import Order.VolumeSelectionTerms
import Order.VolumeCompletion

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

namespace Selection

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {C A : Cloud} {e : Plane ≃ᵢ Plane} {b o : Bool} {f F : Patch}

lemma piece_image (d : FlowLocal.Data a U j p) (d' : FlowLocal.Data a U j q)
    (reg : Regularity a j) (he : handed e b) (hp : Placed p z (C ∪ A))
    (hq : Placed q (e z) (act e (C ∪ A))) (lab : f ∈ labels a j C)
    (nz : piece a (run a U).spacing j p z C A f o F ≠ 0) :
    piece a (run a U).spacing j q (e z) (act e C) (act e A) (twist a j e b f) o
      (patchImage (a.R j) o e b F) = piece a (run a U).spacing j p z C A f o F := by
  have source := active d nz
  have hr : 1000 ≤ a.R j := by have := d.size.big; omega
  have small : a.η ≤ q.L/4 := by
    have k := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (a.R j)) (Swap.K_large a)
    linarith only [d'.long,d'.one j,d'.scale.2.1,k]
  have target := completion_image he hp hq hr d.valid.2.2.1 small lab source.good
  rw [piece,piece,indicator_of_mem target,indicator_of_mem source.good]
  exact chart_eq d d' reg he hp hq lab source

lemma compare (d : FlowLocal.Data a U j p) (d' : FlowLocal.Data a U j q)
    (reg : Regularity a j) (he : handed e b) (hp : Placed p z (C ∪ A))
    (hq : Placed q (e z) (act e (C ∪ A))) (lab : f ∈ labels a j C) (o : Bool) :
    let l := (run a U).spacing
    Concrete.weight a l j p (Volume.view a j p z C f) (down p A) o =
      Concrete.weight a l j q (Volume.view a j q (e z) (act e C) (twist a j e b f))
        (down q (act e A)) o := by
  intro l
  let g := twist a j e b f
  rw [as_sum,as_sum,← (patchEquiv (a.R j) o e b).tsum_eq
    (piece a l j q (e z) (act e C) (act e A) g o)]
  refine congrArg (max (0:ℝ)) (tsum_congr fun F => ?_)
  let G := patchImage (a.R j) o e b F
  change piece a l j p z C A f o F = piece a l j q (e z) (act e C) (act e A) g o G
  by_cases src : piece a l j p z C A f o F = 0
  case neg => exact (piece_image d d' reg he hp hq lab src).symm
  by_cases dst : piece a l j q (e z) (act e C) (act e A) g o G = 0
  · exact src.trans dst.symm
  have target : Placed q (e z) (act e C ∪ act e A) := by rwa [← act_union]
  have back : Placed p (e.symm (e z)) (act e.symm (act e C ∪ act e A)) := by
    rwa [← act_union,act_inverse,e.symm_apply_apply]
  have rev := piece_image d' d reg (Fit.inverse_handed he) target back (twist_label e b lab) dst
  unfold G at rev
  rw [act_inverse,act_inverse,e.symm_apply_apply,twist_inverse e b lab,patchImage_inverse] at rev
  exact rev

end Selection

theorem selection_image (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j →
    ∀ p q : Period, a.radius j ≤ p.L → a.radius j ≤ q.L →
    ∀ (e : Plane ≃ᵢ Plane) (b : Bool), handed e b → ∀ z : Plane, ∀ C A : Cloud,
      Placed p z (C ∪ A) → Placed q (e z) (act e (C ∪ A)) →
      ∀ f ∈ labels a j C, ∀ o : Bool,
        let l := (run a U).spacing
        Concrete.weight a l j p (view a j p z C f) (down p A) o =
          Concrete.weight a l j q (view a j q (e z) (act e C) (twist a j e b f))
            (down q (act e A)) o := by
  filter_upwards [Swap.local_scale w,Swap.fill_size w,FlowLocal.scales w,regularity_image w]
    with a sc fill scale reg
  intro n v c U _ j _ sp p q hp hq e b he z C A cp cq f lab o
  have data (s : Period) (hs : a.radius j ≤ s.L) : FlowLocal.Data a U j s :=
    ⟨n,v,c,sc,sp,fill n v U j sp,scale.1,
      (mul_le_mul_of_nonneg_right scale.2 (Nat.cast_nonneg _)).trans hs⟩
  exact Selection.compare (data p hp) (data q hq) (reg n v U j sp) he cp cq lab o

end Orient.Evo.Volume

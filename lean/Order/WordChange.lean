import Order.LabelCloud
import Order.LabelVolume
import Order.ShiftVolume
import Order.WordPartition

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

private lemma measurable_shift_sum (p : Period) {ι : Type} [Fintype ι]
    {D : (ι → Plane) → ℝ≥0∞} (m : Measurable D) :
    Measurable (fun z : ι → Plane => ∑' v : ι → Lattice, D (fun i => z i + p.shift (v i))) := by
  have coord (i : ι) : Measurable (fun z : ι → Plane => z i) := measurable_pi_apply i
  have shift (v : ι → Lattice) :
      Measurable (fun z : ι → Plane => fun i => z i + p.shift (v i)) :=
    Measurable.of_eval fun i => (coord i).add_const (p.shift (v i))
  exact Measurable.tsum fun v => m.comp (shift v)

variable {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {X : Cloud} {n : ℕ}

theorem word_change (he : 0 < r.a.η) (atlas : ∀ Y, r.admissible j p Y → AtlasOK r j p Y)
    (hx : r.admissible j p X) (size : X.card = n)
    (meas : ∀ b, Measurable (recordDensity r j p γ b)) :
    let b := encode r γ j p X
    sectorMass r γ j p b.word n ≤ ∫⁻ z, recordDensity r j p γ b z := by
  intro b
  have count : b.fixed+b.free = n := (decode_cloud (γ := γ) hx he (atlas X hx)).1.trans size
  let F (z : b.Label → Plane) :=
    ∑' v : b.Label → Lattice, recordDensity r j p γ b (fun i => z i + p.shift (v i))
  have mF : Measurable F := measurable_shift_sum p (meas b)
  let g (x : Fin n → Plane) := ∑ τ : Fin n → Fin (r.a.topBit j+1) → Bool,
    wordTerm r γ j p b.word (labelledCloud x τ)
  refine (labels_volume (b := b) count F mF g p ?_).trans (shift_volume p _ (meas b))
  intro x central inj
  let z (e : b.Label ≃ Fin n) (v : b.Label → Lattice) := fun i => x (e i) + p.shift (v i)
  let term (y : b.Label → Plane) (σ : Paint b (r.a.topBit j+1)) :=
    if gives r j p γ b y σ then ENNReal.ofReal (r.W j p (placeLabels p b y σ)) else 0
  have reindex (e : b.Label ≃ Fin n) :
      F (x ∘ e) = ∑ τ : Fin n → Fin (r.a.topBit j+1) → Bool,
        ∑' v, term (z e v) (transportPaint e τ) := by
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact tsum_congr fun v => (Equiv.sum_comp (transportPaint e) (term (z e v))).symm
  rw [sum_congr rfl (fun e _ => reindex e),sum_comm]
  refine Finset.sum_le_sum fun τ _ => ?_
  unfold wordTerm
  split
  · rename_i h
    obtain ⟨e,v,s,eq⟩ := label_chart (γ := γ) he atlas hx size x inj τ h.1 h.2.symm
    refine le_trans ?_ (single_le_sum (fun _ _ => bot_le) (mem_univ e))
    refine le_trans ?_ (ENNReal.le_tsum v)
    have place : placeLabels p b (z e v) (transportPaint e τ) = labelledCloud x τ :=
      label_image e p x τ central v
    have ok : gives r j p γ b (z e v) (transportPaint e τ) := by
      unfold gives
      rw [place]
      exact ⟨h.1,s,eq⟩
    unfold term
    rw [ite_eq_left ok,place]
  · exact bot_le

end Orient.Rec

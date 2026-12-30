import Orient.PerLim.Insertion

/-! §9.2. Pass from the unrestricted periodic gases to a single DLR state. -/
noncomputable section
open MeasureTheory Filter Topology LJ LJ.Local LJ.Exp
namespace Orient
open PerLim

private lemma large_periods (p : ℕ → Period)
    (ht : Tendsto (fun j => (p j).L) atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j : ℕ, 4 * (2 * (j : ℝ) + 1) < (p (ψ j)).L := by
  have h (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ 4 * (2 * (i : ℝ) + 1) < (p j).L :=
    ((eventually_ge_atTop i).and (ht.eventually (eventually_gt_atTop _))).exists
  choose u hu hL using h
  obtain ⟨φ,hφ,he⟩ := strictMono_subseq_of_id_le hu
  refine ⟨u ∘ φ,he,fun j => lt_of_le_of_lt ?_ (hL (φ j))⟩
  gcongr
  exact hφ.id_le j

theorem periodicLimit : PeriodicLimit := by
  intro m n β μ ℓ q hn hm hb _ _ hq p ht
  have hn' : 2 < n := by linarith
  obtain ⟨ψ,hψ,hL⟩ := large_periods p ht
  let d := p ∘ ψ
  let Q := fun i => (d i).gas m n β μ
  have hd : Tendsto (fun i => (d i).L) atTop atTop := ht.comp hψ.tendsto_atTop
  have hp (i : ℕ) : 4 < (d i).L := by
    change 4 < (p (ψ i)).L
    linarith [hL i,Nat.cast_nonneg (α := ℝ) i]
  have hw (i : ℕ) : (d i).SmallWindow (Exp.box 0) :=
    (d i).small_square _ (by simpa using hp i)
  have htail : Tails n Q := tails_of_refill (μ := μ) hn' hm hb
    (fun i => (d i).gas_prob (hp i) hn' hm hb μ)
    (fun i => (d i).gas_tf (hp i) hn' m β μ)
    (fun i r => (d i).gas_refill (hp i) hn' hm β μ (isBounded_square _ _)
      (measurableSet_cell r) ((d i).cell_small (hp i) r) (hw i))
  have hdom := domination_of_refill (μ := μ) hn' hm hb htail (fun j i hji =>
    (d i).gas_refill (hp i) hn' hm β μ (isBounded_square _ _) (measurableSet_box j)
      ((d i).small_square _ (lt_of_le_of_lt (by gcongr) (hL i))) (hw i))
  have hdlr : ApproxDLR m n β μ Q := by
    refine approx_of_refill hn' hm hb htail ?_
    intro z s _ R
    filter_upwards [hd.eventually (eventually_gt_atTop (4*s)),
      hd.eventually (eventually_gt_atTop (4*(2*(R : ℝ)+1)))] with i hs hR
    exact (d i).gas_refill (hp i) hn' hm β μ (isBounded_square z s) (measurableSet_square z s)
      ((d i).small_square z hs) ((d i).small_square _ hR)
  obtain ⟨P,U,hP,hU,hl⟩ := exists_limit Q htail.prob hdom
  have h : LocalLimit Q P U := ⟨hP,hU,hl⟩
  obtain ⟨φ,hφ,hs,he⟩ := h.subsequence htail (by linarith) ℓ q hq.le
  exact ⟨P,ψ ∘ φ,h.gibbs hn' hm hb htail hdlr,hψ.comp hφ,hs,he⟩

end Orient

import Orient.Vib.Mod.Reference

/-! Removing the continuation in the concrete model; the pressure values
and the cost of activating walls are independent of the score. -/
noncomputable section
open Filter Topology Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {M : ℕ} {a : Params} {U V : Correction} {x c C : ℝ}

lemma Valid.limit (p : Valid a V x c C M) (hm : 0 < M) (U : Correction) (k : ℕ) :
    Tendsto (fun i => pressure (model a M V k i) (sites M) x) atTop
      (𝓝 (approx (D.run a U) V k M x)) := by
  simp_rw [p.pressure_eq hm]
  rw [approx,mass_eq]
  exact ((regularization p.margin p.reg.choose_spec k M).log_limit
    (base_weight p.margin p.reg.choose_spec k M)
    (by unfold startMass; positivity : 0 < startMass M)).const_add _

lemma widen {d : ℕ} {u v : Ensemble d} {A B : ℝ} (e : A ≤ B)
    (q : Nonempty (Ensemble.Activation u v A)) : Nonempty (Ensemble.Activation u v B) := by
  obtain ⟨f⟩ := q
  refine ⟨⟨f.path,f.start,f.stop,f.increase,f.A,?_⟩⟩
  intro s hs
  obtain ⟨g,h,hg,hh,t⟩ := f.taylor s hs
  exact ⟨g,h,hg.mono e,hh,t⟩

lemma wall_limit (p : Valid a V x c C M) (hm : 0 < M) {k l : ℕ} {B : ℝ}
    (h : ∀ n, Nonempty (Ensemble.Activation (model a M V k n x) (model a M V l n x)
      (B*sites M*(step a k l)^2))) (U : Correction) :
    |mass (D.run a U) V k x M - mass (D.run a U) V l x M| ≤ B*(step a k l)^2 := by
  have g := ((p.limit hm U k).sub (p.limit hm U l)).abs
  simp only [approx,add_sub_add_left_eq_sub] at g
  refine le_of_tendsto g (.of_forall fun n => ?_)
  obtain ⟨q⟩ := h n
  have e : 0 < sites M := by unfold sites; positivity
  change |pressure _ _ x - pressure _ _ x| ≤ _
  rw [pressure,pressure,← sub_div,abs_div,abs_of_pos e,div_le_iff₀ e]
  exact q.bound.trans_eq (by ring)

theorem wall_response (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ B > 0, ∀ w, ∃ δ > 0, ∀ᶠ a in table w, ∀ U V L, Regular a.η L V →
      ∀ k l : ℕ, k ≤ l → ∀ x ∈ FinVol.interval a.w,
      ∀ M, 8*2^l ≤ M → ListBound a V x δ M →
      |mass (D.run a U) V k x M - mass (D.run a U) V l x M| ≤ B*(step a k l)^2 := by
  obtain ⟨B,hB,H⟩ := activation tr bl
  refine ⟨B,hB,fun w => ?_⟩
  obtain ⟨δ,c,C,hd,hc,_,q⟩ := uniform_forms w
  refine ⟨δ,hd,?_⟩
  filter_upwards [q,activation_rate w hc] with a g r
  intro U V L reg k l h x hx M hM hh
  have le := one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n := l)
  have hm : 0 < M := by omega
  have p := g V L reg x hx M (by omega) hh
  exact wall_limit p hm (fun n => H p h hM (by unfold startMass; positivity : 0 < startMass M)
    r.1 r.2 n _ _ (p.model_eq hm k n).1 (p.model_eq hm l n).1) U

theorem zero_wall_response (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ B > 0, ∀ w, ∀ᶠ a in table w, ∀ U, ∀ k l : ℕ, k ≤ l → ∀ x ∈ FinVol.interval a.w,
      ∀ M, 8*2^l ≤ M →
      |mass (D.run a U) 0 k x M - mass (D.run a U) 0 l x M| ≤ B*(step a k l)^2 := by
  obtain ⟨B,hB,H⟩ := wall_response tr bl
  refine ⟨B,hB,fun w => ?_⟩
  obtain ⟨δ,_,q⟩ := H w
  filter_upwards [q] with a g
  have r : Regular a.η 0 0 := ⟨fun _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => contDiffAt_const⟩
  exact fun U k l h x hx M hm => g U 0 0 r k l h x hx M hm zero_list

end Orient.Vib.Mod

import Orient.Swap.Loc.Spokes

noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν μ : Channel}
  {F G : Patch} {X A B : Cloud}

def refillTerm (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (A : Cloud) (F : Patch) :=
  let V := patch (a.R j) false
  (∏ v ∈ V.filter (· ∈ band a j), cap (K₀ a*a.R j) ‖F v-ν.1‖) *
    (∏ v ∈ V, Concrete.star (support p (ν.2.1 ∪ A)) (l j) (a.τ/10) (a.τ/8) 1.3
      (F v) (fun k => F (v+eu k))) * 1

lemma refill_sum :
    refill a l j p ν A = max 0 (∑' F : completions a j p ν A false,
      refillTerm a l j p ν A F.val) := rfl

lemma refill_witness (h : 0 < refill a l j p ν A) :
    ∃ F ∈ completions a j p ν A false, refillTerm a l j p ν A F ≠ 0 := by
  by_contra! off
  rw [refill_sum,tsum_congr (fun F => off _ F.property),tsum_zero,max_self] at h
  exact h.false

def address (R : ℕ) (f : Patch) := (f (anchor R), f (anchor R+eu 1))

theorem refill_unique (s : SpokeScale a) (v : a.Valid) (hr : 0 < a.R j)
    (hl : l j ∈ Ioc (0:ℝ) (K₀ a))
    (g : F ∈ completions a j p ν A false) (h : G ∈ completions a j p μ B false)
    (x : ν.2.1 ∪ A = μ.2.1 ∪ B) (z : ν.1 = μ.1)
    (t : refillTerm a l j p ν A F ≠ 0) (u : refillTerm a l j p μ B G ≠ 0)
    (e : address (a.R j) ν.2.2 = address (a.R j) μ.2.2) : F = G := by
  let V := patch (a.R j) false
  have τ := v.2.2.2.2.2.2.1
  have p₁ : FacesGood a (l j) V F :=
    faces_good s τ hl.1 (right_ne_zero_of_mul (left_ne_zero_of_mul t))
  have p₂ : FacesGood a (l j) V G :=
    faces_good s τ hl.1 (right_ne_zero_of_mul (left_ne_zero_of_mul u))
  have sep : ∀ w ∈ extend V, F w ≠ G w → a.η ≤ ‖F w-G w‖ := by
    intro w hw ne
    obtain ⟨b,hb,eb,_⟩ := g.2.2.2.2.2.2.1 w hw
    obtain ⟨c,hc,ec,_⟩ := h.2.2.2.2.2.2.1 w hw
    rw [← x] at hc
    rw [← z] at ec
    have mem : (F w,b.2) ∈ up p ν.1 (ν.2.1 ∪ A) :=
      Finset.mem_image.mpr ⟨b,hb,Prod.ext eb rfl⟩
    have mem' : (G w,c.2) ∈ up p ν.1 (ν.2.1 ∪ A) :=
      Finset.mem_image.mpr ⟨c,hc,Prod.ext ec rfl⟩
    exact (up_sep g.1 ν.1 _ mem _ mem' (fun e => ne (congrArg Prod.fst e))).le
  have fix (w) (hw : w ∈ band a j) (eq : ν.2.2 w = μ.2.2 w) : F w = G w := by
    rw [g.2.2.2.2.2.1 _ hw,h.2.2.2.2.2.1 _ hw,z,eq]
  obtain ⟨ba,bb⟩ := anchor_band a j hr
  have b := fix _ ba (congrArg Prod.fst e)
  have b' := fix _ bb (congrArg Prod.snd e)
  let P := fun w => F w = G w ∧ ∀ k, F (w+eu k) = G (w+eu k)
  have all : ∀ w ∈ V, P w := by
    refine patch_connected P ⟨b,spokes_eq s τ hl p₁ p₂ sep (refill_patch.mpr ba.2) b b'⟩ ?_
    intro w _ k hw h'
    have rev : w+eu k+eu (k+3) = w := by fin_cases k <;> simp [eu,Prod.ext_iff]
    exact ⟨h'.2 k,spokes_eq s τ hl p₁ p₂ sep hw (h'.2 k) (j := k+3) (by rw [rev,h'.1])⟩
  ext1 w
  by_cases hw : w ∈ extend V
  · rcases Finset.mem_union.mp hw with m|m
    · exact (all _ m).1
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := Finset.mem_image.mp m
    exact (all u (Finset.mem_product.mp hu).1).2 k
  exact (g.2.2.2.2.2.2.2.2.1 _ hw).trans (h.2.2.2.2.2.2.2.2.1 _ hw).symm

theorem refill_eq (s : SpokeScale a) (v : a.Valid) (hr : 0 < a.R j)
    (hl : l j ∈ Ioc (0:ℝ) (K₀ a))
    (g : F ∈ completions a j p ν A false) (t : refillTerm a l j p ν A F ≠ 0) :
    refill a l j p ν A = refillTerm a l j p ν A F := by
  rw [refill_sum,tsum_eq_single (⟨F,g⟩ : completions a j p ν A false)]
  · exact max_eq_right (mul_range (mul_range (prod_range fun _ _ => step_range _)
      (prod_range fun _ _ => star_range ..)) ⟨zero_le_one,le_rfl⟩).1
  intro G ne
  by_contra e
  exact ne (Subtype.ext (refill_unique s v hr hl G.property g rfl rfl e t rfl))

theorem refill_le_one (s : SpokeScale a) (v : a.Valid) (hr : 0 < a.R j)
    (hl : l j ∈ Ioc (0:ℝ) (K₀ a)) : refill a l j p ν A ≤ 1 := by
  rcases le_or_gt (refill a l j p ν A) 0 with h|h
  · exact h.trans zero_le_one
  obtain ⟨F,g,t⟩ := refill_witness h
  rw [refill_eq s v hr hl g t]
  exact (mul_range (mul_range (prod_range fun _ _ => step_range _)
    (prod_range fun _ _ => star_range ..)) ⟨zero_le_one,le_rfl⟩).2

end Orient.Swap

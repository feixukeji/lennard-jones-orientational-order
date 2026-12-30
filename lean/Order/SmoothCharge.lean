import Order.PairCut
import Order.ListCharge
import Order.ShortForm

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem smooth_charge (w : Window) :
    ∃ P > 0, ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → ∀ x ∈ interval a.w, Margin a x → 1 ≤ listRadius a →
      ∀ {D M} (p : Frame D M) {r K : ℝ} {ζ : Lattice → ℝ}, 1 ≤ r → 0 < K →
      Protected D (4*listRadius a*r) ζ → (∀ v w, |ζ v-ζ w| ≤ K*distance v w) →
      ∀ (X Y : Field M) (T : Patch), X-Y = p.extend T →
      let W := X-Y
      let Z := p.lift ζ • W
      let H := Mod.shortForm a U x r X Y
      let B := listRadius a
      let u := components D T
      ∃ F : Index D → ℝ, (∀ j, 0 ≤ F j) ∧
        (∑ j, (F j)^26) ≤ (100*Mod.incidenceCost B)^26*(D.card*2:ℕ) ∧
        H Z Z ≤ H W (p.lift ζ • Z) + 4*P*(2*K)^2*normSq u +
          K^2*listFactor B*(∑ i, F i*(u i)^2) := by
  obtain ⟨A,ha,pairs⟩ := Mod.pair_decay w
  obtain ⟨C,hc,fourth⟩ := Mod.lattice_fourth
  refine ⟨A*C, mul_pos ha hc, ?_⟩
  filter_upwards [pairs, Mod.force_table w (le_refl (4/63:ℝ))] with a decay force
  intro U L reg norm hd x hx m hb D M p r K ζ hr hk safe lip X Y T ext W Z H B u
  have coord (j : Index D) : (X-Y) (p.site j) (slot D j).2 = u j := by
    rw [ext]
    exact p.at_slot T j
  have short (k) (h : k ∈ Mod.shortLevels a M r) : (2:ℝ)^k < r := (mem_filter.mp h).2
  obtain ⟨F,nn,moment,lists⟩ := list_charge p m reg hb hk safe lip X Y u coord short
    (fun k i => force U L reg norm hd x m k i)
  refine ⟨F,nn,moment,?_⟩
  have mass : squares W = normSq u := by
    unfold W
    rw [ext, p.squares (u := p.extend T) (fun _ h => p.extend_off T h), normSq]
    exact sum_congr rfl fun j _ => congrArg (fun t : ℝ => t^2) (p.at_slot T j)
  have lift := (pull_spec p.pos p.base p.fit ζ hk.le safe lip).2.2
  have osc (i : Sites M) (v) (hv : v ∈ offsets r) :
      |p.lift ζ (translation p.pos v i) - p.lift ζ i| ≤ 2*K*‖pt v‖ := by
    have near : distance 0 v ≤ 2*(4*listRadius a*r) := by
      linarith only [offset_distance v, ((offsets_iff _ _).mp hv).2, hr,
        mul_le_mul_of_nonneg_right hb (zero_le_one.trans hr)]
    exact (lift i v near).trans
      ((mul_le_mul_of_nonneg_left (offset_distance v) hk.le).trans_eq (by ring))
  have pair := Mod.pair_cut m ha (decay x hx) X Y (p.lift ζ) p.pos
    (by positivity : 0 < 2*K) osc
  have cost : 4*A*(2*K)^2*(∑ v ∈ offsets r, (‖pt v‖^4)⁻¹)*squares W ≤
      4*(A*C)*(2*K)^2*normSq u := by
    rw [mass]
    have sum := fourth (offsets r) (by simp [offsets_iff])
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 4*A*(2*K)^2)).trans_eq (by ring))
      (sum_nonneg fun _ _ => sq_nonneg _)
  have total := add_le_add (pair.trans (add_le_add le_rfl cost)) lists
  rw [add_add_add_comm, ← add_assoc] at total
  exact total

end Orient.Vib.Block

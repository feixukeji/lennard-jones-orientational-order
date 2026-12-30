import Order.CountGradients
import Order.Fibres

/-! Lemma 4.2, for the explicit Borel encoder and its actual words. -/
noncomputable section
open Filter
namespace Orient
open Concrete Rec

theorem lemma42 : Uniform D fun r B => ∀ j, r.Spaced j → Encoding r j B := by
  intro w
  filter_upwards [records w,measurable_pieces w,fibre_geometry w,Fibre.word_length w]
    with a recs meas geo len
  intro h v cold U hu j sp γ g u p
  refine ⟨meas h v cold U hu j sp γ p,?_⟩
  intro X hx b d cells
  obtain ⟨_,sel,k,f,eq,dom,card,pl,dec,_⟩ := recs h v cold U hu j sp γ p X hx
  obtain ⟨rel,mean⟩ := geo h v cold U hu j sp γ p X hx
  refine ⟨sel,k,f,eq,dom,card,pl,dec,rel,?_⟩
  intro μ hμ
  obtain ⟨_,sep,c,w,t,r⟩ := mean μ hμ
  exact ⟨sep,c,w,t,len h v cold U hu j sp γ g u p X hx μ hμ,r⟩

theorem coding : Coding D :=
  fun _ _ w => (lemma42 w).mono fun _ h m v c U hu j _ sp _ => h m v c U hu j sp

end Orient

import DotsCrossKDSource

/-! The ordinary contribution at the chosen place is neutral even up to a boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace DotsLift.CrossPrime.Triad.Duo.Dial
open DotsCurve.Tower.Binary.Duo (point neutral Wave Hand Dial)
open AstraSelmer
open scoped Classical
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {α β:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J] {a:I→V} {s t:G→I}

theorem ordinary_neutral (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {X:G→Tangent V α β e} {D:Board α β s e} {c:V} {p:Tangent V α β e}
    (hX:X=(Dial.source M) a c D+point (rotor hα hm hl ha hs) p)
    (w:V) (E:Board α β t e) :
    neutral e (((Dial.pair M) hα hm hl ha hs ht ho).cup X ((Dial.source M) a w E)):=by
  let P:=(Dial.pair M) hα hm hl ha hs ht ho
  have he:=P.exact_left (x:=point (rotor hα hm hl ha hs) p) ⟨p,fun _=>rfl⟩
    ((Dial.source_one M) hα hm hl ha ht w E)
  have h:=(Dial.source_neutral M) hα hm hl ha hs ht ho c w D E
  rw [hX]
  convert h.add he using 1
  funext g f
  exact P.add _ _ _

end DotsLift.CrossPrime.Triad.Duo.Dial
#print axioms DotsLift.CrossPrime.Triad.Duo.Dial.ordinary_neutral
end

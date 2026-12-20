import ReciprocalSums.PrimeSelection.CrossPHole
import ReciprocalSums.WeilPairing.Binary
import ReciprocalSums.Descent.LocalSpin

/-! Comparison of a binary obstruction with a root-of-unity obstruction,
with a specified possibly missing rational place. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer hiding boundary
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

abbrev UnitPlane := Γ ℚ → Γ ℚ → (Ω ℚ)ˣ

section Binary
variable {F:Type} [Field F] [CharZero F] {L:Subgroup (Γ F)} {z:Γ F→Γ F→Scalar}

theorem encode_iff : Split L 2 (fun g j => encode F (z g j)) ↔ SplitOn L z := by
  constructor
  · rintro ⟨d,hd,ed⟩
    refine ⟨fun g=>decode (d g),fun g=>(hd g).mono fun j e=>congrArg decode e,?_⟩
    intro g hg j hj
    apply injective_encode F
    have e : encode F (z g j) = boundary d g j := (ed g hg).2 j hj
    rw [e,encode_sub,encode_add,encode_decode (ed g hg).1,encode_decode (ed j hj).1,
      encode_decode (ed (g*j) (L.mul_mem hg hj)).1,boundary,fixed_two (ed j hj).1]
  rintro ⟨b,hb,eb⟩
  refine ⟨fun g=>encode F (b g),fun g=>(hb g).mono fun j e=>congrArg (encode F) e,
    fun g hg=>⟨encode_order _,fun j hj=>?_⟩⟩
  change encode F (z g j) = boundary (fun s=>encode F (b s)) g j
  rw [eb g hg j hj,encode_sub,encode_add,boundary,fixed_two (encode_order _)]

theorem decode_trim (hL:IsClosed (L:Set (Γ F)))
    (hs:Split L 4 (fun g j => encode F (z g j))) : SplitOn L z :=
  encode_iff.mp (trim hL (by decide : 0<(2:ℕ)) (fun _ _ _ _ => encode_order _) hs)
end Binary

variable {χ : Quad ℚ} {d : ℚ} {c : UnitPlane} {ℓ : ℕ} [Fact ℓ.Prime]

def unpack (c:UnitPlane) : Function2 := fun g j => decode (c g j)

theorem unpack_class (hc:Cycle ⊤ 2 c) : ClassOn ⊤ (unpack c) := by
  refine ⟨fun p=>(hc.1 p).mono fun _ e=>congrArg decode e,?_⟩
  intro g hg j hj k hk
  have eu (s t:Γ ℚ) : encode ℚ (unpack c s t) = c s t :=
    encode_decode (hc.2 s (by simp) t (by simp)).1
  apply injective_encode ℚ
  rw [encode_add,encode_add,eu,eu,eu,eu,(hc.2 g hg j hj).2 k hk,
    fixed_two (hc.2 j hj k hk).1]

theorem local_unpack (hc:Cycle ⊤ 2 c) (v:Site) (t:Γ ℚ) (L:Subgroup (Γ (atSite v))) :
    Split L 2 (Compass.localValue v t c) ↔
    SplitOn L (fun g j=>unpack c (twistedRes v t g) (twistedRes v t j)) := by
  have he : Compass.localValue v t c = fun g j =>
      encode (atSite v) (unpack c (twistedRes v t g) (twistedRes v t j)) := by
    funext g j
    rw [←encode_map (twistedMap v t)]
    exact congrArg (Units.map (twistedMap v t).toMonoidHom)
      (encode_decode (hc.2 (twistedRes v t g) (by simp) (twistedRes v t j) (by simp)).1).symm
  rw [he]
  exact encode_iff

theorem one_bit (hd:d<0) (hχ:Cuts d χ) (hc:Cycle ⊤ 2 c)
    (hu:Core (Center.cutGroup χ) c)
    (hl:∀v, v≠site ℓ → ∀t, Split ⊤ 2 (Compass.localValue v t c))
    (hs:∀t, Split (decomp (Center.cutGroup χ) (site ℓ) t) 2
      (Compass.localValue (site ℓ) t c)) :
    ∀t, Split ⊤ 2 (Compass.localValue (site ℓ) t c) := by
  have hr : BinaryCore (Center.cutGroup χ) (unpack c) := by
    obtain ⟨U,ho,hn,hi,he⟩ := hu
    exact ⟨U,ho,hn,hi,fun g hg j hj => by simp [unpack,he g hg j hj,decode]⟩
  intro t
  exact (local_unpack hc _ _ _).mpr (one_hole hd hχ (unpack_class hc) hr
    (fun v hv u => (local_unpack hc v u ⊤).mp (hl v hv u))
    (fun u => (local_unpack hc _ _ _).mp (hs u)) t)

end ReciprocalSums.CrossPrime.Govern

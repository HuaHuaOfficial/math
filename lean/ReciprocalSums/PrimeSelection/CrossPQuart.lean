import ReciprocalSums.PrimeSelection.CrossPBit

/-! Single missing place for fourth roots when the square is the
boundary of a two-valued unit cochain.  Fourth roots transform under
the actual local actions; no rational choice of i is made. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer hiding boundary
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c:UnitPlane} {b:Γ ℚ→(Ω ℚ)ˣ}

theorem local_step (hc:Cycle ⊤ 2 (fun g j => c g j / boundary b g j))
    (hb:Loc b) (ho:∀g, b g^4=1) (v:Site) (a:Γ ℚ)
    {L:Subgroup (Γ (atSite v))} (hL:IsClosed (L:Set (Γ (atSite v)))) :
    Split L 4 (Compass.localValue v a c) ↔
      Split L 2 (Compass.localValue v a (fun g j => c g j / boundary b g j)) := by
  let f:=twistedRes v a
  let e:=Units.map (twistedMap v a).toMonoidHom
  let u (g:Γ (atSite v)):=e (b (f g))
  have hu:Loc u:=fun g=>((hb.pre f.continuous) g).mono fun _ h=>congrArg e h
  have eu (g:Γ (atSite v)) (_:g∈L):u g^(2*2)=1:=by
    change e (b (f g))^4=1
    rw [←map_pow,ho,map_one]
  have mf (g:Γ (atSite v)) (x:(Ω ℚ)ˣ) :
      e (actU (f g) x)=actU g (e x):=Units.ext (twisted_scalar v a g x.val)
  have eq : Compass.localValue v a (fun g j => c g j / boundary b g j) =
      (fun g j => Compass.localValue v a c g j / boundary u g j) := by
    funext g j
    change e (c (f g) (f j)/boundary b (f g) (f j))=e (c (f g) (f j))/boundary u g j
    rw [map_div,boundary,boundary,map_div,map_mul,mf,←map_mul f]
  constructor
  · intro hs
    apply trim hL (by decide : 0<(2:ℕ))
    · intro g _ j _
      change e (c (f g) (f j)/boundary b (f g) (f j))^2=1
      rw [←map_pow,(hc.2 (f g) (by simp) (f j) (by simp)).1,map_one]
    rw [eq]
    exact split_difference (N:=2) hs hu eu
  intro hs
  rw [eq] at hs
  exact restore (N:=2) hs hu eu

theorem one_four {d:ℚ} {χ:Quad ℚ} {ℓ:ℕ} [Fact ℓ.Prime]
    (hd:d<0) (hχ:Cuts d χ) (hc:Cycle ⊤ 4 c)
    (hu:Core (Center.cutGroup χ) c)
    {f:Γ ℚ→Scalar} (hf:Loc f)
    (hsq:∀g j, c g j^2=boundary (fun x => encode ℚ (f x)) g j)
    (hl:∀v, v≠site ℓ → ∀a, Split ⊤ 4 (Compass.localValue v a c))
    (hs:∀a, Split (decomp (Center.cutGroup χ) (site ℓ) a) 4
      (Compass.localValue (site ℓ) a c)) :
    ∀a, Split ⊤ 4 (Compass.localValue (site ℓ) a c) := by
  let t : Γ ℚ→(Ω ℚ)ˣ := fun g => encode ℚ (f g)
  have ht : Loc t := fun g => (hf g).mono fun _ e => congrArg (encode ℚ) e
  have hr (g:Γ ℚ) (_:g∈(⊤:Subgroup (Γ ℚ))) :
      t g^2=1 ∧ ∀j∈(⊤:Subgroup (Γ ℚ)), c g j^2=boundary t g j :=
    ⟨encode_order _,fun j _ => hsq g j⟩
  obtain ⟨b,hb,he,hn⟩ := rooted (by decide : 0<(2:ℕ)) ht
  have ho (g:Γ ℚ) : b g^4=1 := by
    change b g^(2*2)=1
    rw [pow_mul,he,(hr g (by simp)).1]
  have hw := reduced (N:=2) hc hb he hr
  have hH : IsClosed (Center.cutGroup χ:Set (Γ ℚ)) :=
    (Center.cutGroup χ).isClosed_of_isOpen (Center.cut_open χ)
  have hz := core_step (N:=2) hH hu ht
    (fun g _ => ⟨(hr g (by simp)).1,fun j _ => hsq g j⟩) hn
  have top (v:Site) : IsClosed ((⊤:Subgroup (Γ (atSite v))):Set (Γ (atSite v))) :=
    isClosed_univ
  intro a
  refine (local_step hw hb ho _ _ (top _)).mpr (one_bit hd hχ hw hz ?_ ?_ a)
  · intro v hv u
    exact (local_step hw hb ho v u (top _)).mp (hl v hv u)
  intro u
  have he' : IsClosed (decomp (Center.cutGroup χ) (site ℓ) u:Set (Γ (atSite (site ℓ)))) :=
    hH.preimage (twistedRes (site ℓ) u).continuous
  exact (local_step hw hb ho (site ℓ) u he').mp (hs u)

end ReciprocalSums.CrossPrime.Govern

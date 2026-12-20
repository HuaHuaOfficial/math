import ReciprocalSums.GaloisActions.CrossGCharge
import ReciprocalSums.GaloisActions.CrossGStrand
import ReciprocalSums.LevelStructures.CrossKDDiscount
import ReciprocalSums.PrincipalSeries.Turn

/-! Attach the opposite row at the same first dyadic place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand)
open ReciprocalSums.Frobenius Filter ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects)
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.CrossPrime.Triad.Duo (Tangent rotor)
variable {χ:Quad ℚ} {α β:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom α β}
    {T:R→+*W} {M:Dial J R}

theorem opposite_at {t:G₂→I}
    (h:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0) (D:I→Geom α β) (g:G₂) (j:I) :
    Triad.place α β dyad a₀⁻¹
      (shiftedPair α β b (orient α β a₀ b₀ D) (twistedRes dyad a₀⁻¹ g) j) =
      Triad.Duo.shifted (α:k₂) (β:k₂) t (fun l=>branchAt α β b₀ (D (-l))) g j :=
  congrFun (congrFun (pair_place (α:=α) (β:=β) a₀ b₀ D h) g) j

/-- The same contraction at the first place, including the expenditure
on the odd primes.  There is only one coboundary over the whole clock. -/
theorem ChargedLift.descends {Y:GI→W→+Geom α β} {δ:R}
    (hy:ChargedLift χ M a T b e C D a₀ b₀ δ Y)
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:∀g,b (twistedRes dyad a₀⁻¹ g)+s g=0)
    (hα:(α:k₂)≠0) (hm:(β:k₂)≠0) (hl:(α:k₂)≠(β:k₂)) (ha:Wave e a) (hs:Hand s)
    (E:Triad.Duo.Board (α:k₂) (β:k₂) s e) (hE:∀j,E.val j=branchAt α β b₀ (D (-j)))
    (Y₀:G₂→Tangent W (α:k₂) (β:k₂) e)
    (hY:∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val) :
    (Triad.Duo.Dial.Descends M) hα hm hl ha hs T ((2:R)^C*δ) E Y₀ := by
  obtain ⟨w,hw,h⟩:=hy
  let w' : R→+Geom (α:k₂) (β:k₂) := (Triad.place α β dyad a₀⁻¹).comp w
  have hcap (x:R) : (2:ℕ)^e • w' x=0:=by
    change (2:ℕ)^e • Triad.place α β dyad a₀⁻¹ (w x) = 0
    rw [←map_nsmul,hw,map_zero]
  let v : Tangent R (α:k₂) (β:k₂) e:=AddMonoidHom.mk' (fun t=>⟨w' t,hcap t⟩)
    (fun x y=>Subtype.ext (map_add w' x y))
  let Z : R→+(G₂→Tangent R (α:k₂) (β:k₂) e) :=
    AddMonoidHom.mk' (fun c=>(Triad.Duo.Dial.source M) a c E) (fun x y=>(Triad.Duo.Dial.source_scaled M) a x y E)
  have hz : (Triad.Duo.Dial.source M) a ((2:R)^C*δ) E=(2:ℕ)^C • (Triad.Duo.Dial.source M) a δ E := by
    change Z _ = (2:ℕ)^C • Z δ
    rw [←map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨v,fun g=>?_⟩
  rw [hz,Pi.sub_apply]
  apply AddMonoidHom.ext
  intro t
  apply Subtype.ext
  change (2:ℕ)^C • ((Triad.Duo.Dial.source M) a δ E g t).val - (Y₀ g (T t)).val =
    G5.CTSk.act (stable (α:k₂) (β:k₂)) g (w' (a (s g)*t)) - w' t
  let Z' : Geom α β→+Geom (α:k₂) (β:k₂):=Triad.place α β dyad a₀⁻¹
  have he:(Y₀ g (T t)).val=Z' (Y (twistedRes dyad a₀⁻¹ g) (T t)):=(hY g (T t)).symm
  rw [he]
  have hg : -(b (twistedRes dyad a₀⁻¹ g))=s g :=
    neg_eq_iff_add_eq_zero.mpr (hr g)
  rw [h _ (hret g),map_sub,map_sub,hg]
  have htw : Z' (G5.CTSk.act (stable α β) (twistedRes dyad a₀⁻¹ g) (w (a (s g)*t))) =
      G5.CTSk.act (stable (α:k₂) (β:k₂)) g (w' (a (s g)*t)) := Triad.place_act dyad a₀⁻¹ g (w (a (s g)*t))
  rw [htw]
  suffices hh: (2:ℕ)^C • ((Triad.Duo.Dial.source M) a δ E g t).val =
      Z' (∑j,(PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
        ((2:ℕ)^C • shiftedPair α β b (orient α β a₀ b₀ D) (twistedRes dyad a₀⁻¹ g) j)) by
    rw [hh,sub_sub_cancel] <;> rfl
  rw [Triad.Duo.Dial.source_value M,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul,map_nsmul]
  have hj:Z' (shiftedPair α β b (orient α β a₀ b₀ D) (twistedRes dyad a₀⁻¹ g) j) =
    Triad.Duo.shifted (α:k₂) (β:k₂) s (fun r=>branchAt α β b₀ (D (-r))) g j:=opposite_at hr D g j
  rw [hj,smul_comm]
  exact congrArg (fun u:I→Geom (α:k₂) (β:k₂)=>
    (PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
      ((2:ℕ)^C • Triad.Duo.shifted (α:k₂) (β:k₂) s u g j)) (funext hE)

theorem attach_at {Y:GI→W→+Geom α β}
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:∀g,b (twistedRes dyad a₀⁻¹ g)+s g=0)
    (hy:Weave.Thread (cutGroup χ) a' (-b) e Y)
    {J':Type} [Fintype J'] (B:Module.Basis J' O W)
    (hα:(α:k₂)≠0) (hm:(β:k₂)≠0) (hl:(α:k₂)≠(β:k₂)) (ha':Wave e a') (hs:Hand s) :
    ∃Y₀:G₂→Tangent W (α:k₂) (β:k₂) e,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha' hs) Y₀ ∧
      ∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val := by
  let q:=twistedRes dyad a₀⁻¹
  let atY:=Weave.restrictAt dyad a₀⁻¹ Y
  have hh (g:G₂) (t:W) : (2:ℕ)^e • atY g t=0 := by
    change (2:ℕ)^e • Triad.place α β dyad a₀⁻¹ (Y (q g) t)=0
    rw [←map_nsmul,hy.apt _ (hret g),map_zero]
  let Y₀ (g:G₂):Tangent W (α:k₂) (β:k₂) e:=AddMonoidHom.mk' (fun t=>⟨atY g t,hh g t⟩)
    (fun x y=>Subtype.ext (map_add (atY g) x y))
  refine ⟨Y₀,⟨fun g=>?_,fun g f=>?_⟩,fun _ _=>rfl⟩
  · have hn (j:J') : ∀ᶠ f in 𝓝 g, Y (q f) (B j)=Y (q g) (B j) :=
      (hy.near (B j)).pre q.continuous g
    filter_upwards [eventually_all.mpr hn] with f hf
    apply Triad.Duo.unique B
    intro j
    apply Subtype.ext
    exact congrArg (Triad.place α β dyad a₀⁻¹) (hf j)
  · apply AddMonoidHom.ext
    intro t
    apply Subtype.ext
    let Z' : Geom α β→+Geom (α:k₂) (β:k₂):=Triad.place α β dyad a₀⁻¹
    change Z' (Y (q (g*f)) t)= Z' (Y (q g) t)+
      G5.CTSk.act (stable (α:k₂) (β:k₂)) g (Z' (Y (q f) (a' (s g)*t)))
    have hg : -(b (q g))=s g := neg_eq_iff_add_eq_zero.mpr (hr g)
    erw [map_mul q g f,hy.law _ (hret g) _ (hret f),AddMonoidHom.add_apply,Weave.step_at,
      Pi.neg_apply,hg,map_add Z']
    exact congrArg (fun z:Geom (α:k₂) (β:k₂)=>Z' (Y (q g) t)+z)
      (Triad.place_act dyad a₀⁻¹ g (Y (q f) (a' (s g)*t)))

end Braid
end ReciprocalSums.CrossPrime.Triad

end

import DotsCTLocalTate
import DotsSubfieldKummer

/-!
# The actual two split restrictions and all finite Kummer terms

No independent choice of a local Selmer line is made. The restricted
cocycle is exactly the conjugated cochain of the ordinary system, and the
value in primary cohomology uses the prescribed place map. In particular
the local primitive need not be torsion. Only globally primary changes of
the chosen primitive are quotiented out.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DotsCT.LocalTwo
open DotsCurve DotsCurve.Center AstraSelmer AddCommGroup
open scoped Classical DotsCurve.Center.System TensorProduct

local notation "F" => ℚ_[2]
variable {d:ℚ} {χ:Quad ℚ}

def Splits (χ:Quad ℚ) : Prop := ∀ σ:Γ F, χ (resGal (Rat.castHom F) σ)=1

theorem of_cut {p:ℕ} (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ F (-(p:ℚ)))) : Splits χ := by
  have he := ((hχ.restrict (Rat.castHom F)).eq_iff cuts_one).mpr (by rw [div_one];exact hs)
  intro σ
  change (AstraSelmer.restrict (Rat.castHom F) χ) σ=1
  exact congrArg (fun x:Quad F => x σ) he

def branchAt (d:ℚ) (a:Γ ℚ) : Geom d →+ Geom (d:F) :=
  (mapGeom (Rat.castHom F) d).comp (actHom d a)

def raw (d:ℚ) (a:Γ ℚ) : (Γ ℚ → Geom d) →+ (Γ F → Geom (d:F)) where
  toFun f σ := branchAt d a (f (a⁻¹ * resGal (Rat.castHom F) σ * a))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem raw_exact (h:Splits χ) (a:Γ ℚ) (P:Geom d) :
    raw d a ((ordinary d).hdiff χ P)=(boundary (d:F) (branchAt d a P)).val := by
  funext σ
  change branchAt d a (if χ (a⁻¹*resGal (Rat.castHom F) σ*a)=1 then
    act d (a⁻¹*resGal (Rat.castHom F) σ*a) P-P else 0)=_
  rw [System.conj_sign,ite_eq_left (h σ)]
  change mapGeom (Rat.castHom F) d (act d a (act d (a⁻¹*resGal (Rat.castHom F) σ*a) P-P)) =
    act (Rat.castHom F d) σ (mapGeom (Rat.castHom F) d (act d a P)) -
      mapGeom (Rat.castHom F) d (act d a P)
  rw [act_sub,←act_mul,←mul_assoc,mul_inv_cancel_left,act_mul,map_sub,mapGeom_act]

theorem raw_of_hcycles (h:Splits χ) (a:Γ ℚ) (f:(ordinary d).hcycles χ) :
    ∃ P:Geom (d:F), (boundary (d:F) P).val=raw d a f.val := by
  obtain ⟨P,hP⟩ := f.property.2.2.2.2 (some ⟨2,Nat.prime_two⟩) a
  exact ⟨P,funext fun σ => hP σ (h σ)⟩

def asBoundary (h:Splits χ) (a:Γ ℚ) (f:(ordinary d).hcycles χ) : primaryZ (d:F) :=
  ⟨boundary (d:F) (raw_of_hcycles h a f).choose,by
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp f.property.2.2.2.1
    refine mem_primaryComponent.mpr ⟨k,Subtype.ext ?_⟩
    change (2:ℕ)^k • (boundary (d:F) (raw_of_hcycles h a f).choose).val=0
    rw [(raw_of_hcycles h a f).choose_spec]
    exact (map_nsmul (raw d a) ((2:ℕ)^k) f.val).symm.trans
      ((congrArg (raw d a) hk).trans (map_zero _))⟩

theorem asBoundary_val (h:Splits χ) (a:Γ ℚ) (f:(ordinary d).hcycles χ) :
    (asBoundary h a f).val.val=raw d a f.val :=
  (raw_of_hcycles h a f).choose_spec

def branchZ (d:ℚ) (h:Splits χ) (a:Γ ℚ) :
    (ordinary d).hcycles χ →+ primaryZ (d:F) where
  toFun := asBoundary h a
  map_zero' := Subtype.ext (Subtype.ext (by
    rw [asBoundary_val]
    exact map_zero (raw d a)))
  map_add' f g := Subtype.ext (Subtype.ext (by
    change (asBoundary h a (f+g)).val.val=(asBoundary h a f).val.val+(asBoundary h a g).val.val
    rw [asBoundary_val,asBoundary_val,asBoundary_val]
    exact map_add (raw d a) f.val g.val))

theorem on_exact {a:Γ ℚ} (h:Splits χ)
    {f:(ordinary d).hcycles χ} {P:Geom d} (hf:f.val=(ordinary d).hdiff χ P) :
    (branchZ d h a f).val=boundary (d:F) (branchAt d a P) := by
  apply Subtype.ext
  change (asBoundary h a f).val.val=_
  rw [asBoundary_val,hf,raw_exact h]

def branchClass (d:ℚ) (h:Splits χ) (a:Γ ℚ) : (ordinary d).hcycles χ →+ image (d:F) :=
  ((primaryClass (d:F)).comp (branchZ d h a)).codRestrict _ (by
    intro f
    change forgetPrimary (d:F) (primaryClass (d:F) (branchZ d h a f))=0
    rw [forget_class]
    exact cl_boundary _)

def branchLoc (d:ℚ) (h:Splits χ) (a:Γ ℚ) : (ordinary d).HSel χ →+ image (d:F) :=
  QuotientAddGroup.lift _ (branchClass d h a) (by
    intro f hf
    obtain ⟨P,hP,hb⟩ := ((ordinary d).hcls_zero χ f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp hP
    apply Subtype.ext
    exact (primaryClass_zero (branchZ d h a f)).mpr ⟨branchAt d a P,
      mem_primaryComponent.mpr ⟨k,(map_nsmul (branchAt d a) ((2:ℕ)^k) P).symm.trans
        ((congrArg (branchAt d a) hk).trans (map_zero _))⟩,
      (on_exact (d:=d) (a:=a) (f:=f) (P:=P) h hb.symm).symm⟩)

theorem termAt (h:Splits χ) (a:Γ ℚ) {P:Geom d} {Q:Points (d:F)} {n:ℕ}
    {x:(ordinary d).HSel χ} (he:branchAt d a P=emb (d:F) Q)
    (hg:(ordinary d).HLevel χ P n x) :
    Term n Q (branchLoc (χ:=χ) d h a x) := by
  obtain ⟨R,f,hR,hf,rfl⟩ := hg
  exact ⟨branchAt d a R,branchZ d h a f,(map_nsmul (branchAt d a) ((2:ℕ)^n) R).symm.trans
      ((congrArg (branchAt d a) hR).trans he),on_exact (a:=a) (f:=f) h hf,rfl⟩

theorem squareAt (h:Splits χ) (a:Γ ℚ) (hm:(d:F)≠0) (hl:(d:F)≠1)
    {P:Geom d} {Q:Points (d:F)} {g:Tate ((ordinary d).HSel χ)}
    (he:branchAt d a P=emb (d:F) Q) (hg:(ordinary d).HKummer χ P g) :
    tateMap (branchLoc (χ:=χ) d h a) g=linePoint hm hl Q := by
  apply tate_ext
  intro n
  exact (termAt h a he (hg n)).unique (line_term hm hl Q n)

theorem embedded (h:Splits χ) (a:Γ ℚ) (P:overQuadratic d χ) :
    ∃! Q:Points (d:F), branchAt d a P.val=emb (d:F) Q := by
  have he : (ordinary d).hdiff χ P.val=0 := by
    funext σ
    change (if χ σ=1 then act d σ P.val-P.val else 0)=0
    split
    next hh =>
      exact sub_eq_zero.mpr (P.property σ hh)
    rfl
  have hz : boundary (d:F) (branchAt d a P.val)=0 := by
    apply Subtype.ext
    exact (raw_exact h a P.val).symm.trans ((congrArg (raw d a) he).trans (map_zero _))
  obtain ⟨Q,hQ⟩ := emb_of_boundary hz
  exact ⟨Q,hQ.symm,fun R hR => emb_inj (hR.symm.trans hQ.symm)⟩

def localPoint (d:ℚ) (h:Splits χ) (a:Γ ℚ) :
    overQuadratic d χ →+ Points (d:F) where
  toFun P := (embedded h a P).exists.choose
  map_zero' := emb_inj (by
    rw [←(embedded h a (0:overQuadratic d χ)).exists.choose_spec,map_zero (emb (d:F))]
    exact map_zero (branchAt d a))
  map_add' P Q := emb_inj (by
    rw [←(embedded h a (P+Q)).exists.choose_spec,map_add (emb (d:F)),
        ←(embedded h a P).exists.choose_spec,←(embedded h a Q).exists.choose_spec]
    exact map_add (branchAt d a) P.val Q.val)

theorem split_square (h:Splits χ) (a:Γ ℚ) (hm:(d:F)≠0) (hl:(d:F)≠1)
    {P:overQuadratic d χ} {g:Tate ((ordinary d).HSel χ)}
    (hg:(ordinary d).HKummer χ P.val g) :
    tateMap (branchLoc (χ:=χ) d h a) g=linePoint hm hl (localPoint d h a P) :=
  squareAt h a hm hl (embedded h a P).exists.choose_spec hg

theorem branch_square (h:Splits χ) (a:Γ ℚ) (hm:(d:F)≠0) (hl:(d:F)≠1)
    {P:Points d} {g:Tate ((ordinary d).HSel χ)} (hg:(ordinary d).HKummer χ (base d P) g) :
    tateMap (branchLoc (χ:=χ) d h a) g=linePoint hm hl (atTwo d P) := by
  refine squareAt h a hm hl ?_ hg
  change mapGeom (Rat.castHom F) d (act d a (base d P))=_
  rw [act_base]
  exact geom_atTwo P

end DotsCT.LocalTwo
#print axioms DotsCT.LocalTwo.of_cut
#print axioms DotsCT.LocalTwo.raw_exact
#print axioms DotsCT.LocalTwo.on_exact
#print axioms DotsCT.LocalTwo.termAt
#print axioms DotsCT.LocalTwo.squareAt
#print axioms DotsCT.LocalTwo.embedded
#print axioms DotsCT.LocalTwo.split_square
#print axioms DotsCT.LocalTwo.branch_square
end
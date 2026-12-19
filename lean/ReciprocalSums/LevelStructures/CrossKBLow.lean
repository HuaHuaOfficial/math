import ReciprocalSums.LevelStructures.CrossKBSkew
import ReciprocalSums.LevelStructures.CrossKOrbit
import ReciprocalSums.WeilPairing.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open ReciprocalSums.WeilPairing.Descent (Split Cycle Core dyadic_core)
open ReciprocalSums.WeilPairing (Symbols UnitsAdd push times_nat twistedMap)
open ReciprocalSums.WeilPairing.Clock (Fit Dual headStep turn turn_zero turn_step turn_period turn_add loc_sum)
open Artin (act act_zero act_add act_one)
section
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e:ℕ}
variable {x y z:ℕ→Geom α β} {C D:Row α β}
variable (hα:α≠0) (hm:β≠0) (hl:α≠β)

lemma form_sub_left (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hα hm hl n e (x-y) z=form hα hm hl n e x z-form hα hm hl n e y z:=by
  apply eq_sub_iff_add_eq.mpr
  rw [←form_left hα hm hl (hx.sub hy) hy hz,sub_add_cancel]

lemma form_sub_right (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hα hm hl n e x (y-z)=form hα hm hl n e x y-form hα hm hl n e x z:=by
  apply eq_sub_iff_add_eq.mpr
  rw [←form_right hα hm hl hx (hy.sub hz) hz,sub_add_cancel]

private lemma split_of_add {B:Γ K→UnitsAdd (Ω K)}
    (hB:Loc B) (hpow:∀g∈H,(2:ℕ)^e • B g=0)
    (he:∀g∈H,∀f∈H, form hα hm hl n e (C g) (skew α β s n g (D f))=
      B g+push g (B f)-B (g*f)) :
    Split H (2^e) (mix hα hm hl s n e C D):=by
  refine ⟨fun g=>(B g).toMul,fun g=>(hB g).mono fun j k=>congrArg Additive.toMul k,
    fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · rw [←times_nat,hpow g hg]
    rfl
  · exact congrArg Additive.toMul (he g hg f hf)

theorem wall_left (hs:Dual H t s n e) (hd:Ready H s n e D)
    (hx:Fit n e x) (he:∀g∈H,C g=skew α β t n g x-x) :
    Split H (2^e) (mix hα hm hl s n e C D):=by
  refine split_of_add hα hm hl (B:=fun g=>form hα hm hl n e x (D g))
    (loc_form hα hm hl (x:=fun _=>x) (y:=D)
      (fun _ _=>Eventually.of_forall fun _=>rfl) hd.loc n e)
    (fun g hg=>form_root hα hm hl hx (hd.support g hg)) ?_
  intro g hg f hf
  have hf':=hd.support f hf
  rw [he g hg,hd.law g hg f hf,
    form_sub_left hα hm hl (fit_skewed hx t g) hx (fit_skewed hf' s g),
    form_right hα hm hl hx (fit_skewed hf' s g) (hd.support g hg),
    covariant hα hm hl hs hg hx hf']
  abel

theorem wall_right (hs:Dual H t s n e) (hc:Ready H t n e C)
    (hy:Fit n e y) (he:∀g∈H,D g=skew α β s n g y-y) :
    Split H (2^e) (mix hα hm hl s n e C D):=by
  refine split_of_add hα hm hl (B:=fun g=> -form hα hm hl n e (C g) (skew α β s n g y)) ?_ ?_ ?_
  · have b:=loc_form hα hm hl (x:=C) (y:=fun g=>skew α β s n g y) hc.loc
      (loc_skew (g:=fun g=>g) (f:=fun _=>y) continuous_id hs.loc
        (fun _ _=>Eventually.of_forall fun _=>rfl) n) n e
    exact fun g=>(b g).mono fun j hj=>congrArg Neg.neg hj
  · intro g hg
    rw [←zero_sub,nsmul_sub,nsmul_zero,form_root hα hm hl (hc.support g hg) (fit_skewed hy s g),sub_zero]
  · intro g hg f hf
    have hf':=hc.support f hf
    have hy':=fit_skewed hy s f
    rw [he f hf,map_sub,hc.law g hg f hf,dual_multiply hs hg hf hy,
      form_sub_right hα hm hl (hc.support g hg) (fit_skewed hy' s g) (fit_skewed hy s g),
      form_left hα hm hl (fit_skewed hf' t g) (hc.support g hg) (fit_skewed hy' s g),
      covariant hα hm hl hs hg hf' hy',map_neg]
    abel

theorem walls (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D)
    (hw:C∈Walls α β t n e ∨ D∈Walls α β s n e) :
    Split H (2^e) (mix hα hm hl s n e C D):=by
  rcases hw with ⟨x,hx,bx,rfl⟩ | ⟨y,hy,by',rfl⟩
  · exact wall_left hα hm hl hs hd (x:=x) ⟨hx,bx⟩ (fun _ _=>rfl)
  · exact wall_right hα hm hl hs hc (y:=y) ⟨hy,by'⟩ (fun _ _=>rfl)

end

section
variable {α β:ℚ} (hα:α≠0) (hm:β≠0) (hl:α≠β)
variable {H:Subgroup (Γ ℚ)} {t s:Γ ℚ→ℕ} {n e:ℕ}
variable {C D:Row α β}

def pass (v:Site) (a:Γ ℚ) (C:Row α β) : Row (placeMap v α) (placeMap v β) :=
  fun g j=>Triad.place α β v a (C (twistedRes v a g) j)

theorem transport (v:Site) (a:Γ ℚ) (g:Γ (atSite v)) (u:ℕ→Geom α β)
    (t:Γ ℚ→ℕ) (n:ℕ) (j:ℕ) :
    Triad.place α β v a (skew α β t n (twistedRes v a g) u j)=
    skew (placeMap v α) (placeMap v β) (t ∘ twistedRes v a) n g (Triad.place α β v a ∘ u) j:=by
  rw [skew_apply,map_sum,skew_apply]
  refine sum_congr rfl fun l _=>?_

  rw [map_nsmul,Triad.place_act]
  rfl
theorem Ready.at_place (hc:Ready H t n e C) (v:Site) (a:Γ ℚ) :
    Ready (H.comap (twistedRes v a).toMonoidHom) (t ∘ twistedRes v a) n e (pass v a C):=by
  refine ⟨fun g hg=>?_,fun j g=>?_,fun g hg f hf=>?_⟩
  · have h:=hc.support (twistedRes v a g) hg
    exact ⟨fun j hj=>by rw [pass,h.tail j hj,map_zero],
      fun j=>by rw [pass,←map_nsmul,h.kill j,map_zero]⟩
  · exact (((hc.loc j).pre (twistedRes v a).continuous) g).mono
      fun f h=>congrArg (Triad.place α β v a) h
  · funext j
    rw [pass,map_mul,hc.law (twistedRes v a g) hg (twistedRes v a f) hf,
      Pi.add_apply,map_add,transport]
    rfl


theorem twisted_pair (v:Site) (a:Γ ℚ)
    (ha:placeMap v α≠0) (ht:placeMap v β≠0) (hu:placeMap v α≠placeMap v β)
    (n:ℕ) (P Q:Geom α β) :
    Units.map (twistedMap v a).toMonoidHom (pairing hα hm hl n P Q) =
    pairing ha ht hu n (Triad.place α β v a P) (Triad.place α β v a Q):=by
  change Units.map (closureMap (placeMap v)).toMonoidHom
    (Units.map (a⁻¹).toRingHom.toMonoidHom (pairing hα hm hl n P Q))=_
  rw [equivariant]
  exact Triad.embed hα hm hl ha ht hu _ (over_base (placeMap v) α) (over_base (placeMap v) β) _ _ _

theorem mix_twisted (v:Site) (a:Γ ℚ) (ha:placeMap v α≠0) (ht:placeMap v β≠0) (hu:placeMap v α≠placeMap v β)
    (s:Γ ℚ→ℕ) (n e:ℕ) (C D:Row α β) (g f:Γ (atSite v)) :
    Units.map (twistedMap v a).toMonoidHom
      (mix hα hm hl s n e C D (twistedRes v a g) (twistedRes v a f))=
      mix ha ht hu (s ∘ twistedRes v a) n e (pass v a C) (pass v a D) g f:=by
  rw [mix_prod,map_prod,mix_prod]
  refine prod_congr rfl fun j _=>?_
  rw [twisted_pair hα hm hl v a ha ht hu,transport]
  rfl

end

end ReciprocalSums.CrossPrime.Triad.Bank
end

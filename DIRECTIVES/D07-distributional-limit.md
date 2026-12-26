# D07 — Stochastic against unmeasured

**Phase 2. Problems: [P3](../PROBLEMS.md#p3-stochasticity-against-ignorance), [P12](../PROBLEMS.md#p12-morphogenesis-as-prediction). Status: not started.**

## 1. Why

When matched systems diverge, the divergence is either intrinsic or caused by state that
was not measured. Passive observation cannot tell these apart, and they call for
opposite responses: one for more state measurement, the other for abandoning trajectory
prediction in favour of distributional prediction. Confusing them misdirects the whole
upper half of the campaign, and the error is silent either way.

## 2. High what

A decision procedure that, for a given system and outcome, returns *intrinsic* or
*unmeasured* with stated operating characteristics, validated on positive and negative
controls where the answer is known by construction.

The controls are the substance of this directive. A procedure that has never been run on
a system known to be intrinsically stochastic, and on one known to be deterministic given
hidden state, has no established error rate and cannot be relied on where the answer is
unknown.

## 3. Low what

*Replaceable.* Intervene on the suspected latent state rather than measuring more of it:
if synchronising or clamping a candidate hidden variable reduces outcome divergence
below what it was, that variable was carrying information; if divergence is unchanged
across every variable that can be clamped, the residual is a candidate for intrinsic. Run
in a system where divergence is large and the ceiling is known. Known-stochastic controls
can be built from systems whose randomness is physically imposed; known-deterministic
controls from systems where the hidden variable is set by the experimenter and concealed
from the analysis.

*Recognition conditions for replacement:* clamping perturbs the system, so a reduction in
divergence may be an effect of the clamp rather than evidence about the variable. If
clamp artifacts cannot be controlled, the approach must move to designs that condition on
naturally occurring variation in the candidate variable instead.

## 4. Released

The system and outcome; which variables are candidates; the clamping method; the
divergence statistic; the construction of controls; how "intrinsic" is operationalised as
a bound rather than an absolute.

## 5. Friction

- **Unit of independence:** the matched pair or clone set, which is the unit that
  diverges.
- **Matched null:** a sham clamp with the same handling and no state effect. Handling
  alone reduces divergence in many systems (F14, F40).
- **Asymmetry:** "intrinsic" can only ever be a bound — no finite experiment excludes an
  unmeasured variable (F23). The finding must be reported as a bound on how much any
  unmeasured variable could explain, never as proof of randomness.
- **Regression to the mean** contaminates divergence measured from extreme starting
  states (F14).

## 6. Falsifier

Retired for a system when the procedure has validated operating characteristics there.
Refuted as framed if clamping cannot be made specific — if every intervention that
reduces divergence also perturbs the outcome directly — in which case intrinsic and
unmeasured are not separable by intervention in that system and the honest output is a
statement that the distinction is undecidable there, which is itself worth publishing.

## 7. Negative result

Publish the bound. A statement that at most a stated fraction of outcome variance can be
attributed to any unmeasured variable is the most valuable form this result takes, and it
is what permits an upper-layer objective to be legitimately changed from trajectory to
distribution rather than abandoned.

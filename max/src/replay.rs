//! Internal witness families shared by extraction and regression tests.

pub(crate) mod curl {
    pub(crate) use crate::curl_budget::{
        CurlBudgetAdjoint, CurlBudgetError, CurlBudgetMetric, CurlBudgetPrimal, CurlBudgetSystem,
        CurlBudgetVector, ReceiptCurlBudgetError, ReceiptCurlBudgetSystem, SquaredCurlBudget,
    };
    pub(crate) use crate::ellipsoid_curl::{
        EllipsoidCurlCheck, EllipsoidCurlDimension, EllipsoidCurlError, EllipsoidCurlInput,
        EllipsoidCurlMetric, EllipsoidCurlPair, EllipsoidCurlSupport, EllipsoidCurlTable,
        EllipsoidCurlUpper, EllipsoidParameterMetric, RationalChunk, RationalValue,
        ReceiptEllipsoidCurlSystem,
    };
    pub(crate) use crate::frozen_work::{
        FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt,
        FrozenWorkSource, FrozenWorkTest, FrozenWorkValue,
    };
    pub(crate) use crate::reciprocal_gradient::{
        GradientDefectBlock, GradientDefectError, GradientDefectResidual, GradientDefectRows,
        GradientDefectWeight, GradientDefectWitness, ReciprocalGradientSystem,
    };
    pub(crate) use crate::work_curl::{WorkCurlBlock, WorkCurlError, WorkCurlRows, WorkCurlSystem};
}

#[cfg(test)]
pub(crate) mod whitney {
    pub(crate) use crate::exterior_cancellation::{
        ExteriorCancellationError, ExteriorCancellationModel, ExteriorCancellationWitness,
        ExteriorDefectRow, ExteriorFactorTerm, ExteriorModelError, ExteriorPathError,
        ExteriorPathVertex, ExteriorPositivePath, ExteriorPrefixError, ExteriorPrefixWitness,
        ExteriorRowOwner, ExteriorStencilTerm,
    };
    pub(crate) use crate::patch_curl::{
        PatchSide, WhitneyChartEvidence, WhitneyChartIdentity, WhitneyEdge, WhitneyGeometryError,
        WhitneyMesh, WhitneyPatchAdjoint, WhitneyPatchChainAdjoint, WhitneyPatchChainCheck,
        WhitneyPatchChainCurlSystem, WhitneyPatchChainError, WhitneyPatchChainGeometry,
        WhitneyPatchChainSource, WhitneyPatchChainVector, WhitneyPatchCheck,
        WhitneyPatchCoordinates, WhitneyPatchCurlSystem, WhitneyPatchError, WhitneyPatchGeometry,
        WhitneyPatchGraphAdjoint, WhitneyPatchGraphCurlSystem, WhitneyPatchGraphError,
        WhitneyPatchGraphGeometry, WhitneyPatchGraphSource, WhitneyPatchSource,
        WhitneyPatchTreeAdjoint, WhitneyPatchTreeCurlSystem, WhitneyPatchTreeError,
        WhitneyPatchTreeGeometry, WhitneyPatchTreeSource, WhitneyPort, WhitneyTickLength,
    };
    pub(crate) use crate::planar_pec_bank::{
        PlanarPecSquareBankError, PlanarPecSquareBankForm, PlanarPecSquareBankWitness,
        PlanarPecSquareField, PlanarPecSquareRead, VerifiedPlanarPecSquareBank,
    };
    pub(crate) use crate::rotation_polygon::{
        PolygonCompileError, PolygonInteger, PolygonLimits, PolygonMatrix, PolygonRegistration,
        PolygonRegistrationError, PolygonReplayError, PolygonRotationRow, PolygonRowError,
        PolygonVertex, PolygonWeight, PolygonWitness, PolygonWord, RotationResetPolygon,
    };
    pub(crate) use crate::whitney_remesh::{
        PlanarApplyError, PlanarCoarseField, PlanarFineField, PlanarHarmonicAmplitude,
        PlanarHarmonicWitness, PlanarLoopCirculation, PlanarLoopObservationError,
        PlanarLoopObservationWitness, PlanarLoopRetention, PlanarLoopWord, PlanarLoopWordError,
        PlanarLoopWordRetention, PlanarMeshError, PlanarMeshLevel, PlanarTimeEdgeError,
        PlanarTimeEdgeResult, PlanarVacuumEndpoint, PlanarVacuumStep, PlanarWhitneyRemap,
        PlanarWhitneySplit, PlanarWhitneyTriangle, PlanarWriteError, PlanarWriteWitness,
        VerifiedPlanarLoopObservation, VerifiedPlanarLoopTimeEdge, VerifiedPlanarLoopWord,
    };
}

#[cfg(test)]
pub(crate) mod circuit {
    pub(crate) use crate::two_bath_covariance::{
        Bath, TwoBathCovarianceError, TwoBathExteriorForm, TwoBathFrame, TwoBathHotGram,
        TwoBathVariances,
    };
}

#[cfg(test)]
pub(crate) mod euler {
    pub(crate) use crate::{
        euler_word, guard_face_envelope_replay, guard_face_euler_word, implicit_euler_rows,
        ledger_step, rational_envelope_violation, switched_quadratic_read,
    };
}

#[cfg(test)]
pub(crate) mod fracture {
    pub(crate) use crate::{collective_fracture, fracture_load_interval};
}

#[cfg(test)]
mod collective_fracture;
#[cfg(test)]
mod curl_budget;
#[cfg(test)]
mod ellipsoid_curl;
#[cfg(test)]
mod euler_anchor;
#[cfg(test)]
mod euler_window;
#[cfg(test)]
mod euler_word;
#[cfg(test)]
mod exterior_cancellation;
#[cfg(test)]
mod exterior_positive_path;
#[cfg(test)]
mod fixtures;
#[cfg(test)]
mod fracture_load_interval;
#[cfg(test)]
mod frozen_work;
#[cfg(test)]
mod gradient_defect_errors;
#[cfg(test)]
mod guard_face_envelope_replay;
#[cfg(test)]
mod guard_face_euler_word;
#[cfg(test)]
mod implicit_euler_rows;
#[cfg(test)]
mod ledger_step;
#[cfg(test)]
mod planar_pec_bank;
#[cfg(test)]
mod rational_envelope_violation;
#[cfg(test)]
mod receipt_curl;
#[cfg(test)]
mod reciprocal_gradient;
#[cfg(test)]
mod rotation_polygon;
#[cfg(test)]
mod switched_quadratic_read;
#[cfg(test)]
mod two_bath_covariance;
#[cfg(test)]
mod whitney_patch_chain;
#[cfg(test)]
mod whitney_patch_curl;
#[cfg(test)]
mod whitney_patch_fixture;
#[cfg(test)]
mod whitney_patch_graph;
#[cfg(test)]
mod whitney_patch_graph_cuts;
#[cfg(test)]
mod whitney_patch_graph_trees;
#[cfg(test)]
mod whitney_patch_tree;
#[cfg(test)]
mod whitney_patch_tree_cuts;
#[cfg(test)]
mod whitney_remesh;
#[cfg(test)]
mod whitney_remesh_period;
#[cfg(test)]
mod whitney_remesh_scalar;
#[cfg(test)]
mod work_curl;

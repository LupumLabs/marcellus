use super::*;

use crate::commands::HaarMacroPriorLearningContract;

#[derive(Serialize)]
struct MacroPriorDeploymentIdentity {
    training_learning_contract: HaarMacroPriorLearningContract,
    synthesis_path: HaarMacroPriorSynthesisPath,
}

#[test]
fn direct_physical_report_identity_is_stable() {
    let actual = serde_json::to_value(MacroPriorDeploymentIdentity {
        training_learning_contract: HaarMacroPriorLearningContract::DirectPhysicalHaarMlp256,
        synthesis_path: HaarMacroPriorSynthesisPath::DirectPhysicalHaar,
    })
    .unwrap();
    assert_eq!(
        actual,
        serde_json::json!({
            "training_learning_contract": "direct_physical_haar_mlp256",
            "synthesis_path": "direct_physical_haar"
        })
    );
}

#[test]
fn factorized_physical_report_identity_is_stable() {
    let identity = MacroPriorDeploymentIdentity {
        training_learning_contract: HaarMacroPriorLearningContract::FactorizedPhysicalHaarMlp256,
        synthesis_path: HaarMacroPriorSynthesisPath::FactorizedPhysicalHaar,
    };

    assert_eq!(
        serde_json::to_value(identity).unwrap(),
        serde_json::json!({
            "training_learning_contract": "factorized_physical_haar_mlp256",
            "synthesis_path": "factorized_physical_haar"
        })
    );
}
